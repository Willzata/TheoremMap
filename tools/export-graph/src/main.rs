//! export-graph: declaration dependency graph from a lean4export NDJSON file.
//!
//! Usage: export-graph <file.ndjson[.zst]> <out.jsonl>
//!
//! The export lists names, universe levels and expressions (each with an id,
//! children referring to earlier ids), then declarations that point at
//! expression ids. Expressions are kept in compact arrays (CSR layout), and
//! when a declaration arrives the constants its type and value use are found
//! by an iterative DFS over the expression DAG. A per-expression stamp array
//! marks visited nodes, so no per-search set is allocated.
//!
//! One output line per declaration:
//!   {"name", "kind", "type_deps", "value_deps", "type_size", "value_size",
//!    "safety", "trivial_prop", "false_hypothesis"}
//! Inductive types, constructors and recursors are emitted separately, with
//! the edges `Lean.collectAxioms` follows (an inductive "uses" its ctors).

use serde_json::Value;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Read, Write};
use std::time::Instant;

const T_LEAF: u8 = 0;
const T_CONST: u8 = 1; // kids[start] is a *name* id, not an expression
const T_LAM: u8 = 2; // kids: type, body
const T_FORALL: u8 = 3; // kids: type, body
const T_OTHER: u8 = 4;

#[derive(Default)]
struct Exprs {
    start: Vec<u64>,
    kids: Vec<u32>,
    tag: Vec<u8>,
    stamp: Vec<u32>,
}

impl Exprs {
    fn push(&mut self, id: u64, tag: u8, kids: &[u32]) {
        assert_eq!(id as usize, self.tag.len(), "expression ids must be dense and in order");
        self.start.push(self.kids.len() as u64);
        self.kids.extend_from_slice(kids);
        self.tag.push(tag);
        self.stamp.push(0);
    }
    fn kids_of(&self, e: usize) -> &[u32] {
        let s = self.start[e] as usize;
        let t = if e + 1 < self.start.len() { self.start[e + 1] as usize } else { self.kids.len() };
        &self.kids[s..t]
    }
    /// Constants (name ids) used by the expression at `root`; returns DAG size.
    fn consts(&mut self, root: u32, epoch: u32, out: &mut Vec<u32>, stack: &mut Vec<u32>) -> u64 {
        let mut size = 0u64;
        stack.push(root);
        while let Some(e) = stack.pop() {
            let e = e as usize;
            if self.stamp[e] == epoch {
                continue;
            }
            self.stamp[e] = epoch;
            size += 1;
            let s = self.start[e] as usize;
            if self.tag[e] == T_CONST {
                out.push(self.kids[s]);
                continue;
            }
            let t = if e + 1 < self.start.len() { self.start[e + 1] as usize } else { self.kids.len() };
            for i in s..t {
                let k = self.kids[i];
                if self.stamp[k as usize] != epoch {
                    stack.push(k);
                }
            }
        }
        size
    }
}

enum Part {
    Anon,
    Str(Box<str>),
    Num(u64),
}

struct Names {
    pre: Vec<u32>,
    part: Vec<Part>,
    cache: Vec<Option<Box<str>>>,
}

impl Names {
    fn new() -> Self {
        Names { pre: vec![0], part: vec![Part::Anon], cache: vec![Some("".into())] }
    }
    fn push(&mut self, id: u64, pre: u32, part: Part) {
        assert_eq!(id as usize, self.pre.len(), "name ids must be dense and in order");
        self.pre.push(pre);
        self.part.push(part);
        self.cache.push(None);
    }
    fn full(&mut self, id: u32) -> Box<str> {
        if let Some(s) = &self.cache[id as usize] {
            return s.clone();
        }
        let p = self.full(self.pre[id as usize]);
        let me = match &self.part[id as usize] {
            Part::Anon => String::new(),
            Part::Str(s) => s.to_string(),
            Part::Num(n) => n.to_string(),
        };
        let s: Box<str> = if p.is_empty() { me.into() } else { format!("{p}.{me}").into() };
        self.cache[id as usize] = Some(s.clone());
        s
    }
}

fn u(v: &Value) -> u32 {
    v.as_u64().expect("expected an integer id") as u32
}

struct Ctx {
    ex: Exprs,
    names: Names,
    epoch: u32,
    stack: Vec<u32>,
    true_id: Option<u32>,
    false_id: Option<u32>,
}

impl Ctx {
    fn deps(&mut self, roots: &[u32]) -> (Vec<u32>, u64) {
        self.epoch += 1;
        let mut out = Vec::new();
        let mut size = 0;
        for &r in roots {
            size += self.ex.consts(r, self.epoch, &mut out, &mut self.stack);
        }
        out.sort_unstable();
        out.dedup();
        (out, size)
    }
    fn is_const(&self, e: u32, name: Option<u32>) -> bool {
        let e = e as usize;
        name.is_some() && self.ex.tag[e] == T_CONST && Some(self.ex.kids[self.ex.start[e] as usize]) == name
    }
    /// `fun x₁ … xₙ => True`
    fn trivial_prop(&self, value: u32) -> bool {
        let mut e = value;
        while self.ex.tag[e as usize] == T_LAM {
            e = self.ex.kids_of(e as usize)[1];
        }
        self.is_const(e, self.true_id)
    }
    /// `∀ … (h : False) …, _`
    fn false_hyp(&self, ty: u32) -> bool {
        let mut e = ty;
        while self.ex.tag[e as usize] == T_FORALL {
            let k = self.ex.kids_of(e as usize);
            if self.is_const(k[0], self.false_id) {
                return true;
            }
            e = k[1];
        }
        false
    }
}

fn main() -> std::io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: export-graph <file.ndjson[.zst]> <out.jsonl>");
        std::process::exit(2);
    }
    let file = File::open(&args[1])?;
    let reader: Box<dyn Read> = if args[1].ends_with(".zst") {
        let mut d = zstd::stream::read::Decoder::new(file)?;
        d.window_log_max(31)?;
        Box::new(d)
    } else {
        Box::new(file)
    };
    let reader = BufReader::with_capacity(1 << 24, reader);
    let mut out = BufWriter::with_capacity(1 << 24, File::create(&args[2])?);
    let mut cx = Ctx {
        ex: Exprs::default(),
        names: Names::new(),
        epoch: 0,
        stack: Vec::new(),
        true_id: None,
        false_id: None,
    };
    let t0 = Instant::now();
    let mut lines = 0u64;
    let mut decls = 0u64;

    let mut emit = |cx: &mut Ctx, out: &mut BufWriter<File>, name: u32, kind: &str, ty: Option<u32>,
                    val_roots: &[u32], extra_deps: &[u32], safety: &str| -> std::io::Result<()> {
        let (td, tsize) = match ty { Some(t) => cx.deps(&[t]), None => (vec![], 0) };
        let (mut vd, vsize) = cx.deps(val_roots);
        vd.extend_from_slice(extra_deps);
        vd.sort_unstable();
        vd.dedup();
        let trivial = kind == "def" && val_roots.len() == 1 && cx.trivial_prop(val_roots[0]);
        let falseh = kind == "theorem" && ty.map_or(false, |t| cx.false_hyp(t));
        let n = cx.names.full(name);
        let tds: Vec<Box<str>> = td.iter().map(|&i| cx.names.full(i)).collect();
        let vds: Vec<Box<str>> = vd.iter().map(|&i| cx.names.full(i)).collect();
        let rec = serde_json::json!({
            "name": &*n, "kind": kind, "type_deps": tds, "value_deps": vds,
            "type_size": tsize, "value_size": vsize, "safety": safety,
            "trivial_prop": trivial, "false_hypothesis": falseh,
        });
        writeln!(out, "{rec}")
    };

    for line in reader.lines() {
        let line = line?;
        lines += 1;
        if lines % 50_000_000 == 0 {
            eprintln!("{lines} lines, {} exprs, {decls} decls, {:.0}s", cx.ex.tag.len(), t0.elapsed().as_secs_f64());
        }
        let v: Value = serde_json::from_str(&line).expect("bad JSON line");
        let o = v.as_object().expect("record must be an object");
        if let Some(id) = o.get("ie") {
            let id = id.as_u64().unwrap();
            if let Some(a) = o.get("app") {
                cx.ex.push(id, T_OTHER, &[u(&a["fn"]), u(&a["arg"])]);
            } else if let Some(a) = o.get("lam") {
                cx.ex.push(id, T_LAM, &[u(&a["type"]), u(&a["body"])]);
            } else if let Some(a) = o.get("forallE") {
                cx.ex.push(id, T_FORALL, &[u(&a["type"]), u(&a["body"])]);
            } else if let Some(a) = o.get("letE") {
                cx.ex.push(id, T_OTHER, &[u(&a["type"]), u(&a["value"]), u(&a["body"])]);
            } else if let Some(a) = o.get("const") {
                cx.ex.push(id, T_CONST, &[u(&a["name"])]);
            } else if let Some(a) = o.get("proj") {
                cx.ex.push(id, T_OTHER, &[u(&a["struct"])]);
            } else if let Some(a) = o.get("mdata") {
                cx.ex.push(id, T_OTHER, &[u(&a["expr"])]);
            } else {
                cx.ex.push(id, T_LEAF, &[]); // bvar, sort, literals, fvar, mvar
            }
            continue;
        }
        if let Some(id) = o.get("in") {
            let id = id.as_u64().unwrap();
            if let Some(a) = o.get("str") {
                let s = a["str"].as_str().unwrap();
                cx.names.push(id, u(&a["pre"]), Part::Str(s.into()));
                if a["pre"].as_u64() == Some(0) {
                    if s == "True" { cx.true_id = Some(id as u32); }
                    if s == "False" { cx.false_id = Some(id as u32); }
                }
            } else if let Some(a) = o.get("num") {
                cx.names.push(id, u(&a["pre"]), Part::Num(a["i"].as_u64().unwrap()));
            }
            continue;
        }
        if o.contains_key("il") || o.contains_key("meta") {
            continue;
        }
        decls += 1;
        if let Some(d) = o.get("thm") {
            emit(&mut cx, &mut out, u(&d["name"]), "theorem", Some(u(&d["type"])), &[u(&d["value"])], &[], "safe")?;
        } else if let Some(d) = o.get("def") {
            let safety = d["safety"].as_str().unwrap_or("safe").to_string();
            emit(&mut cx, &mut out, u(&d["name"]), "def", Some(u(&d["type"])), &[u(&d["value"])], &[], &safety)?;
        } else if let Some(d) = o.get("opaque") {
            let safety = if d["isUnsafe"].as_bool() == Some(true) { "unsafe" } else { "safe" };
            emit(&mut cx, &mut out, u(&d["name"]), "opaque", Some(u(&d["type"])), &[u(&d["value"])], &[], safety)?;
        } else if let Some(d) = o.get("axiom") {
            let safety = if d["isUnsafe"].as_bool() == Some(true) { "unsafe" } else { "safe" };
            emit(&mut cx, &mut out, u(&d["name"]), "axiom", Some(u(&d["type"])), &[], &[], safety)?;
        } else if let Some(d) = o.get("quot") {
            emit(&mut cx, &mut out, u(&d["name"]), "quot", Some(u(&d["type"])), &[], &[], "safe")?;
        } else if let Some(d) = o.get("inductive") {
            for t in d["types"].as_array().unwrap() {
                let ctors: Vec<u32> = t["ctors"].as_array().unwrap().iter().map(u).collect();
                emit(&mut cx, &mut out, u(&t["name"]), "inductive", Some(u(&t["type"])), &[], &ctors, "safe")?;
            }
            for c in d["ctors"].as_array().unwrap() {
                emit(&mut cx, &mut out, u(&c["name"]), "constructor", Some(u(&c["type"])), &[], &[], "safe")?;
            }
            for r in d["recs"].as_array().unwrap() {
                let rhs: Vec<u32> = r["rules"].as_array().unwrap().iter().map(|x| u(&x["rhs"])).collect();
                emit(&mut cx, &mut out, u(&r["name"]), "recursor", Some(u(&r["type"])), &rhs, &[], "safe")?;
            }
        } else {
            eprintln!("unknown record: {}", &line[..line.len().min(200)]);
        }
    }
    out.flush()?;
    eprintln!(
        "done: {lines} lines, {} names, {} exprs, {decls} decl records, {:.0}s",
        cx.names.pre.len(), cx.ex.tag.len(), t0.elapsed().as_secs_f64()
    );
    Ok(())
}
