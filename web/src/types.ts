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
  blueprint?: { kind?: string; title?: string; statement?: string; url?: string };
  source?: string;
  routine: boolean;
  cluster?: number | null;
  checks_ok?: boolean;
  lenses?: string[];
}

export interface Report {
  title?: string;
  by?: string;
  written_by?: string;
  surprise?: string;
  surprise_decl?: string;
  blueprint_url?: string;
  blueprint_entries?: number;
  drift?: Record<string, number>;
  drift_controls?: Record<string, Record<string, number>>;
  findings?: { title: string; text: string; decl?: string }[];
  lenses?: {
    key: string; concept: string; count: number; nearest_to_main: number | null;
    share_of_main_resting_on_it: number; precision: { yes: number; n: number; interval: [number, number] };
  }[];
  export?: { zip: string; files: string[]; note: string; bytes: number } | null;
  topic_flow?: {
    nodes: { id: number; layer: number; x: number; y: number; needed: number; main: boolean }[];
    edges: { from: number; to: number; weight: number; bridges: string[] }[];
    links_total: number;
    links_between_topics: number;
  };
  results: number;
  red: number;
  amber: number;
  compressed: number;
  proof_lines: [number, number];
  project_lines: [number, number] | null;
  summarised: number;
  evals: Record<string, string>;
}

export interface Topic {
  id: number;
  size: number;
  title: string;
  summary: string;
}

export interface Story {
  title?: string;
  overview?: string;
  steps?: { names: string[]; text: string }[];
  check?: { ok: boolean };
}

export interface Bundle {
  name: string;
  root: string;
  story: Story | null;
  report?: Report;
  clusters?: Topic[];
  nodes: Decl[];
}
