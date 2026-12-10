// Line diff for showing what compression removed and added.

export type DiffLine = { kind: "same" | "removed" | "added"; text: string };

// Longest common subsequence of lines (compared trimmed, so re-indentation
// does not count as a change), then walk it to label every line.
export function lineDiff(before: string, after: string): DiffLine[] {
  const a = before.split("\n");
  const b = after.split("\n");
  const n = a.length, m = b.length;
  const key = (s: string) => s.trim();
  // lcs[i][j] = LCS length of a[i:] and b[j:]
  const lcs: number[][] = Array.from({ length: n + 1 }, () => new Array(m + 1).fill(0));
  for (let i = n - 1; i >= 0; i--)
    for (let j = m - 1; j >= 0; j--)
      lcs[i][j] = key(a[i]) === key(b[j]) ? lcs[i + 1][j + 1] + 1 : Math.max(lcs[i + 1][j], lcs[i][j + 1]);
  const out: DiffLine[] = [];
  let i = 0, j = 0;
  while (i < n && j < m) {
    if (key(a[i]) === key(b[j])) {
      out.push({ kind: "same", text: a[i] });
      i++;
      j++;
    } else if (lcs[i + 1][j] >= lcs[i][j + 1]) out.push({ kind: "removed", text: a[i++] });
    else out.push({ kind: "added", text: b[j++] });
  }
  while (i < n) out.push({ kind: "removed", text: a[i++] });
  while (j < m) out.push({ kind: "added", text: b[j++] });
  return out;
}

// The declaration with its proof replaced: everything up to the first `:=`
// outside brackets, then the new proof.
export function withProof(source: string, proof: string): string {
  let depth = 0;
  for (let i = 0; i < source.length - 1; i++) {
    const c = source[i];
    if ("([{⟨".includes(c)) depth++;
    else if (")]}⟩".includes(c)) depth--;
    else if (depth === 0 && c === ":" && source[i + 1] === "=") return source.slice(0, i) + ":= " + proof;
  }
  return proof;
}
