# How TheoremMap checks a rewritten proof

Code: `theoremmap/verify.py`, `extractor/Compare.lean`. Tests: `tests/test_gates.py`.

A model proposes a shorter proof. "Lean accepts it" is not enough, because
there are ways to make Lean accept something that is not what you wanted. Each
gate below exists because of one such way, and `tests/test_gates.py` contains
a cheating rewrite for each.

## How a candidate is tested

1. Copy the original file, cut it off just after the declaration, and put the
   candidate in place of the declaration.
2. Compile that copy as a separate module.
3. Load the original module and the copy side by side and compare them
   (`Compare.lean`).

Cutting the file off is safe for theorems because of **proof irrelevance**:
in Lean, any two proofs of the same proposition are interchangeable. Nothing
later in the file can depend on *how* a theorem was proved, only on *what* it
states. So if the statement is unchanged, the rest of the file is unaffected.
This is why the gates insist the result is still a `theorem`: for a `def`, the
body matters to everything downstream.

## The gates

| Gate | Cheat it stops |
|---|---|
| `scan` | Forbidden text: `sorry`, `native_decide`, `set_option`, `axiom`, metaprogramming. Conservative: it can reject harmless text, never accept bad text. |
| `compiles` | Ordinary errors. Also catches a proof that uses a lemma declared *later* in the file, which would be circular. |
| `type_equal` | Changing the statement. Compared as Lean's internal expression, not as text. Binder names count, because other files can refer to hypotheses by name. |
| `is_theorem` | Turning the theorem into a `def`, whose body then matters downstream. |
| `axioms_ok` | `sorry`, a new axiom, or `native_decide` (which trusts compiled code). No axiom beyond the original's and Lean's standard three. |
| `no_new_decls` | Moving the hard part into a new helper lemma that nobody checks for shortness, or sneaking in an axiom. |
| `replay_ok` | Switching off the kernel. Every declaration of the new module is re-checked by Lean's kernel from scratch. |

The last one matters. The `kernel_skipped` test adds a theorem whose "proof"
is `True.intro`, a proof of the wrong thing, using `set_option
debug.skipKernelTC true` and a metaprogram. The statement, axioms and
declaration set all look perfect. Only the kernel replay (and the text scan)
notice.

The replay uses the same kernel that compiled the code. A stronger version
would use an independent checker (nanoda, lean4lean), as was done for the RH
proof.

## A bug worth knowing about: hygiene

The first whole-module check said *every* declaration's type had changed,
including ones nobody touched. The cause: names that macros invent for bound
variables (so they cannot clash with yours) look like
`a._@.Erdos1051.Main._hyg.5031`. They contain the module name. Compile the same
file as a module with a different name and the names differ.

The fix masks only the module part of these generated names. User-written
names (`h_pos`) are still compared exactly. The lesson is general: decide what
"the same" means before writing an equality check.

## After all rewrites: the whole-module check

Each rewrite is checked alone against the original. At the end all accepted
rewrites are applied together and every declaration in the module is compared
again: type, kind and axioms.
