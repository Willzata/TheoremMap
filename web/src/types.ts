export type Status = "red" | "amber" | "green";

export interface Card {
  intuition?: string;
  idea?: string;
  statement_latex?: string;
  ingredients?: { name: string; role: string }[];
  hypotheses?: { name: string; role: string }[];
}

export interface Decl {
  id: string;
  kind: string;
  module: string;
  type: string;
  status: Status;
  flags: string[];
  blast: number;
  depth: number;
  lines: number;
  x: number;
  y: number;
  deps: string[];
  users: string[];
  summary?: Card;
  compressed?: { old_lines: number; new_lines: number; source: string; proof?: string | null };
  drift?: { verdict: string | null; reason: string };
  blueprint?: { kind?: string; title?: string; statement?: string };
  source?: string;
}

export interface Bundle {
  name: string;
  nodes: Decl[];
}
