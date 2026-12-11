import katex from "katex";

// Renders text that mixes prose and mathematics.
//
// 1. Delimited maths ($..$, $$..$$, \(..\), \[..\]) is rendered with KaTeX.
// 2. `math`: a field that should be a formula (statement_latex) but came
//    back without delimiters is rendered as one formula.
// 3. In the remaining prose, words that are plain-text maths (a_n, 2^{k+1},
//    log(a_n)/2^n) are rendered too. Lean identifiers (round1_h_aux, words
//    joined by underscores) and anything in backticks are left alone.

const DELIMITED = /(\$\$[\s\S]+?\$\$|\$[^$]+?\$|\\\([\s\S]+?\\\)|\\\[[\s\S]+?\\\])/;
const LEAN_NAME = /^[A-Za-z][\w']*(?:[._][A-Za-z][\w']{2,})+$/;
const LATEX_CMD = /\\[a-zA-Z]+/;

// Shorthands used by the projects' blueprints (Strong PNT's macros file).
const MACROS: Record<string, string> = {
  "\\C": "\\mathbb{C}", "\\R": "\\mathbb{R}", "\\Q": "\\mathbb{Q}", "\\Z": "\\mathbb{Z}",
  "\\N": "\\mathbb{N}", "\\F": "\\mathbb{F}", "\\E": "\\mathbb{E}", "\\T": "\\mathbb{T}",
  "\\D": "\\mathbb{D}", "\\Cx": "\\mathbb{C}", "\\1": "\\mathbf{1}", "\\eps": "\\varepsilon",
  "\\re": "\\operatorname{Re}", "\\im": "\\operatorname{Im}", "\\rad": "\\operatorname{rad}",
  "\\diag": "\\operatorname{diag}", "\\Arg": "\\operatorname{Arg}",
};

function render(tex: string, display = false): string | null {
  try {
    return katex.renderToString(tex, { displayMode: display, throwOnError: true, strict: "ignore", macros: { ...MACROS } });
  } catch {
    return null;
  }
}

// Plain-text maths to TeX: x^(a+b) becomes x^{a+b}, function names upright,
// unicode symbols as commands.
const UNI: Record<string, string> = {
  "−": "-", "·": "\\cdot ", "⋯": "\\cdots ", "…": "\\ldots ", "↦": "\\mapsto ", "→": "\\to ",
  "≤": "\\le ", "≥": "\\ge ", "≠": "\\ne ", "∞": "\\infty ", "ε": "\\varepsilon ", "δ": "\\delta ",
  "σ": "\\sigma ", "ρ": "\\rho ", "ζ": "\\zeta ", "∈": "\\in ", "∑": "\\sum ", "∏": "\\prod ",
};

function bracePowers(s: string): string {
  // ^( ... ) and _( ... ) with balanced parentheses become ^{ ... } and _{ ... }
  let out = "";
  for (let i = 0; i < s.length; i++) {
    if ((s[i] === "^" || s[i] === "_") && s[i + 1] === "(") {
      let depth = 0, j = i + 1;
      for (; j < s.length; j++) {
        if (s[j] === "(") depth++;
        else if (s[j] === ")" && --depth === 0) break;
      }
      if (j < s.length) {
        out += s[i] + "{" + s.slice(i + 2, j) + "}";
        i = j;
        continue;
      }
    }
    out += s[i];
  }
  return out;
}

function asciiToTex(s: string): string {
  s = bracePowers(s);
  s = s.replace(/[−·⋯…↦→≤≥≠∞εδσρζ∈∑∏]/g, (c) => UNI[c] ?? c);
  return s.replace(/\b(log|exp|sin|cos|tan|max|min|lim|sup|inf|deg|gcd|frac|Re|Im)\b(?=\s*[({])/g, (m) =>
    m === "frac" ? "\\operatorname{frac}" : m === "Re" || m === "Im" ? `\\operatorname{${m}}` : `\\${m} `);
}

function looksLikeMath(word: string): boolean {
  if (!/[_^]/.test(word)) return false;
  if (LEAN_NAME.test(word)) return false;
  return /[A-Za-z0-9)}]\s*[_^]/.test(word);
}

function Prose({ text }: { text: string }) {
  // keep `code` as code; elsewhere split into words, keeping the spaces
  const parts = text.split(/(`[^`]+`)/);
  return (
    <>
      {parts.map((p, i) => {
        if (p.startsWith("`") && p.endsWith("`")) return <code key={i}>{p.slice(1, -1)}</code>;
        return p.split(/(\s+)/).map((w, j) => {
          // [\s\S] so pieces containing a newline still match
          const m = w.match(/^([\s\S]*?)([.,;:!?]*)$/);
          const core = m ? m[1] : w, tail = m ? m[2] : "";
          if (core && looksLikeMath(core)) {
            const html = render(asciiToTex(core));
            if (html)
              return (
                <span key={`${i}-${j}`}>
                  <span dangerouslySetInnerHTML={{ __html: html }} />
                  {tail}
                </span>
              );
          }
          return <span key={`${i}-${j}`}>{w}</span>;
        });
      })}
    </>
  );
}

export function TeX({ text, math = false }: { text: string; math?: boolean }) {
  if (!text) return null;
  if (math && !DELIMITED.test(text) && (LATEX_CMD.test(text) || /[_^]/.test(text))) {
    const html = render(text);
    if (html) return <span dangerouslySetInnerHTML={{ __html: html }} />;
  }
  const parts = text.split(DELIMITED);
  return (
    <>
      {parts.map((p, i) => {
        const display = p.startsWith("$$") || p.startsWith("\\[");
        const inline = !display && ((p.startsWith("$") && p.endsWith("$") && p.length > 1) || p.startsWith("\\("));
        if (!display && !inline) return <Prose key={i} text={p} />;
        const body = display ? p.slice(2, -2) : p.startsWith("$") ? p.slice(1, -1) : p.slice(2, -2);
        const html = render(body, display);
        return html ? <span key={i} dangerouslySetInnerHTML={{ __html: html }} /> : <span key={i}>{p}</span>;
      })}
    </>
  );
}
