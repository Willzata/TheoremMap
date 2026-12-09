# ProofLens
Refactors Lean Proofs 

Stage 1: Static AST & Dependency Extraction (Zero Hallucination)

• How it works: Uses Lean 4’s built-in metaprogramming (or tools like LeanDojo / pantograph) to compile the target repository and extract the exact Directed Acyclic Graph (DAG) of every def, lemma, and theorem.
• Metadata captured per node:
	• Exact formal Lean 4 type signature and proof body.
	• Line count, tactic count, and compile time.
	• Blast radius (Centrality): How many downstream theorems depend on this lemma.
	• Audit risk flags: Automatically flags sorrys, custom axioms, non-standard imports, or unusually bloated "brute-force" proofs (e.g., 400 lines of tactics for a 1-line statement).

Stage 2: Verifier-in-the-Loop Proof Compression (The "Refactorer")

• How it works: AI provers often write repetitive, winding proofs. ProofLens runs an iterative LLM + Lean compiler loop on bloated nodes:
	1. Identifies dead hypotheses, redundant have blocks, and verbose tactic chains.
	2. Prompts an LLM to propose a cleaner, idiomatic Mathlib4 replacement (e.g., swapping 40 lines of manual algebra for linarith or ring).
	3. Runs lake env lean to verify the compressed proof compiles with zero errors and zero sorrys, keeping the shorter version only if it passes 100%.

Stage 3: Bottom-Up Semantic Summarization (Topological Translation)

• How it works: Instead of feeding an LLM a 10,000-line file all at once (where it loses context), ProofLens walks the dependency graph from the bottom up (from basic helper lemmas to the main theorem):
	• Each node is summarized using only its own formal statement + the verified summaries of its direct child dependencies.
	• Outputs a 3-tier explanation for every node:
		1. One-line intuition (plain English).
		2. Mathematical move (e.g., "Applies Stepanov's method via iterated theta lifts to bound root multiplicity").
		3. Formal statement (clean LaTeX + original Lean 4 code).

Stage 4: Semantic Concept Clustering (Auto-Tagging)

• Embeds node summaries and type signatures to automatically group thousands of helper lemmas into high-level mathematical "islands" (e.g., Analytic Bounds, Curve Geometry, Prime Sieve Helpers, Boilerplate Coercions).

The Web GUI: An Interactive Mathematical Knowledge Graph

Instead of staring at a wall of .lean files in VS Code, a mathematician opens ProofLens in their browser and gets an interactive, Obsidian/Neo4j-style Knowledge Graph Explorer tailored specifically for formal proofs.

1. The Canvas (Left/Center — 70% of Screen)

• Semantic Zoom Levels:
	• Macro View (Architecture Map): Zoomed all the way out, individual helper lemmas collapse into glowing Concept Clusters (colored islands showing major phases of the proof and how they feed into the final theorem at the top).
	• Meso View (Theorem Flow): Zooming in splits clusters into key theorems and major lemmas, connected by directional arrows showing logical flow.
	• Micro View (Tactic Anatomy): Zooming into a stubborn or suspicious lemma reveals its internal have sub-steps so you can inspect the exact micro-steps.
• Visual Encoding (At-a-Glance Auditing):
	• Node Size: Scales by downstream impact (how much of the proof collapses if this lemma is wrong).
	• Node Color / Border:
		• 🟢 Green: Verified, concise, idiomatic Mathlib proof.
		• 🟡 Amber: Verified, but bloated/brute-force AI code (candidate for refactoring).
		• 🔴 Red / Pulsing: Uses custom axioms, sorry, or non-standard definitions that require immediate human scrutiny.
• Interactive "Blast Radius" & Path Highlighting:
	• Hovering over any node dims the rest of the graph and illuminates upstream dependencies (what this lemma relies on) in blue, and downstream consequences (what breaks if this is wrong) in orange.

2. The Control Bar (Top Header)

• Natural-Language & Symbolic Search: Search by English concept ("where does it bound prime gaps?"), Mathlib theorem name, or Lean type signature.
• Filter Toggles: "Hide Boilerplate Coercions", "Show Only Custom Definitions" (crucial for inspecting brand-new definitions like "absolute shtuki"), or "Show Refactored Diffs Only".
• Trust Score / Audit Progress Bar: Tracks what percentage of the graph has been human-reviewed or auto-compressed.

3. The Inspector Drawer (Right Panel — 30% of Screen)

Clicking any node slides open a clean, tabbed inspection drawer:
• Tab 1: Human Intuition (Default)
	• Displays the Plain-English Summary, rendered LaTeX math formula, and a bulleted list of "Key Ingredients Used" (clickable links to its direct dependencies).
• Tab 2: Side-by-Side Diff (AI Bloat vs. Compressed)
	• Shows the original raw AI Lean 4 code next to the ProofLens-compressed version (e.g., "Reduced from 184 lines → 22 lines; verified by Lean 4.14"), with a button to export a clean GitHub Pull Request.
• Tab 3: "Ask This Lemma" (Grounded Mini-Chat)
	• A tightly scoped AI assistant grounded strictly in that node’s formal AST and verified dependencies—allowing a mathematician to ask "Why did the AI need hypothesis h_pos here?" without the LLM hallucinating outside context.
