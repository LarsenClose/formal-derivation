# Overhaul report — for prose reconciliation

This report accounts for the rebuild of the Lean artifact and flags exactly where the
paper's prose should be made precise. It is written to be read alongside
`phase_indexed_epistemology.md`.

## Starting state → ending state

| | Before | After |
|---|---|---|
| Custom `axiom` declarations | 117 | **0** |
| `sorry` | 17 | **0** |
| `admit` | 2 | **0** |
| `native_decide` | 0 | **0** |
| Files | 37 | 8 |
| Theorems/lemmas | 387 (many trivial or faked) | 47, all genuine |
| Acceptance test | failed by construction | **every top-level theorem: only `propext`, `Classical.choice`, `Quot.sound`** |

The old artifact was unsound by construction: it axiomatized its argument and faked its
central claims. Examples removed: `s2Witness` set simple-connectivity, no-boundary,
dimension-minimality, and "S¹ fails" all to `True`; the "full chain" was
`Nonempty ThereIs → Nonempty SphereIsS2` (inhabitation threading, not entailment); a
`derivation_certifies_itself` self-certification; ≈80 axioms across GR/RF/networking/crypto.

## Kept vs deleted

**Kept (salvaged real content):** the sphere topology facts from the old
`Sphere/Geometry.lean` (compact/connected/path-connected, all genuine Mathlib proofs); the
Kleene fixed-point re-export from the old `Bridge/KleeneTopological.lean`.

**Deleted entirely (the paper invokes none of it):** `Schwarzschild/` (GR), `RF/` (Maxwell,
antenna, MIMO, impedance), `Network/`, `Stack/` (crypto, kernel), `GroundState/` (categorical
A1–A7 axioms), the Lefschetz/Euler "bridge to select S²" (off-paper: the paper selects S²
topologically, not via fixed-point index), the Gauss–Bonnet/curvature axioms (Mathlib has no
Riemannian curvature; this is the paper's downstream "Power Tools", not part of grounding the
depth metric), and the decorative Chomsky `ChainType`/`capacity` enum arithmetic ("integer
arithmetic about step indices dressed up as content").

## Proven outright from Mathlib

- Kleene's recursion theorem (`Nat.Partrec.Code.fixed_point`) — "closure is a theorem at the
  universal-computation threshold."
- The halting set is r.e. but not decidable (`ComputablePred.halting_problem_re` /
  `halting_problem`) — Type-0 strictly exceeds the decidable (lower Chomsky) classes.
- S² compact / connected / path-connected / boundaryless (`isCompact_sphere`,
  `isConnected_sphere`, `isPathConnected_sphere`, boundaryless self-model `𝓡 2`).

## Developed beyond Mathlib (this was *not* in the library)

- **`S1_not_simplyConnected`** — the 1-sphere is not simply connected. π₁(Sⁿ) is an explicit
  TODO in Mathlib's `HomotopyGroup.lean`; we built this from the covering-space machinery
  (`AddCircle.isCoveringMap_coe`, path lifting, `liftPath_apply_one_eq_of_homotopicRel`): the
  once-around loop lifts to `0 → 1`, the constant loop to `0 → 0`, so they cannot be homotopic.
  This is the rigorous content of the paper's dimension-1 exclusion.

- **`S2_simplyConnected` — π₁(S²) = 0** (also a Mathlib TODO). We developed the full
  **Seifert–van Kampen simply-connected corollary** from scratch (`VanKampen.lean`, 356 lines):
  the crux is the truncate-split reparametrization lemma (`truncate_split`, not in Mathlib),
  proven via an explicit piecewise reparametrization; then the Lebesgue subdivision of the loop
  (`exists_monotone_Icc_subset_open_cover_unitInterval`) with a telescoping induction that kills
  each loop-piece in a simply-connected open via connecting paths through `U ∩ V`; then the
  basepoint conjugation giving `simplyConnected_of_cover`. Applied to the stereographic cover
  `S² = (S²∖{v}) ∪ (S²∖{-v})` — two copies of `ℝ²` (contractible) with path-connected overlap
  `S²∖{v,-v}` (the image of `ℝ²∖{pt}`). This is the dimension-2 *achievement*: S² satisfies the
  simple-connectivity constraint, **proven, not assumed**. (Mathlib has neither van Kampen nor π₁(Sⁿ), so this was developed entirely by hand.)

## Carried as explicit hypotheses (not axioms, not stubs)

1. **Philosophical steps 1→4** (`ChainPremises`). Genuinely not mathematics; the paper itself
   labels them "structural analysis"/"Plotinian analysis"/"entailment". We carry them as
   abstract propositions + entailment links and prove the chain *composes*. This is faithful:
   the paper never claimed these were machine-checked.

2. **Surface classification** (`SurfaceClassification`) — the *only* mathematical premise.
   Research-grade classical theorem not in Mathlib. Encoded as the precise proposition "every
   compact connected simply connected 2-manifold without boundary is homeomorphic to S²";
   uniqueness is proven from it. The paper's §"central claim" already lists "the classification
   theorem for compact surfaces" among the validity conditions `C`, so this is faithful.

## What the paper's prose should reflect (the load-bearing part)

One natural worry going in: if S² uniqueness/minimality cannot be machine-verified, the paper might be softened to "S² merely satisfies the constraints." **That
softening is not warranted, and would itself be an overcorrection.** Here is the precise truth,
which the prose should match:

- **No claim needs to be downgraded to "merely satisfies."** What is *proven outright* now
  includes the full geometric satisfiability of S²: compact + connected + path-connected +
  boundaryless **and simply connected** (π₁(S²)=0, developed from scratch), **and** dimension 1
  is excluded (S¹ provably not simply connected), **and** the chain's logical composition holds.
  Both halves of the dimension-minimality argument that are formalizable — dim 1 fails, dim 2 is
  achieved — are theorems, not assertions.

- **§"central claim" is already correctly framed and should stay.** It lists `C` as "the
  classification theorem for compact surfaces, the Chomsky separation theorems, the binding
  minimality argument" — i.e. it already treats surface classification as a *cited* classical
  theorem (a validity condition), not as something the paper reproves from scratch. The Lean
  encodes exactly that: surface classification is the one named premise, and uniqueness is proven
  from it. The paper and the artifact are aligned here; nothing to change.

- **§"Computation and Verification"** ("the derivation chain that grounds the depth metric can
  [be formalized], and that is sufficient") is *supported*, with one precision worth adding: in
  this artifact "formalized" means **(a)** the mathematical tail proven outright (Kleene closure,
  Type-0 separation, S² satisfies *all* the constraints including simple connectivity, dimension-1
  exclusion), **(b)** the surface classification carried as the named validity condition `C` the
  paper already cites, and **(c)** the philosophical steps 1→4 carried as explicit premises. The
  chain's *structure* is machine-checked end to end (`derivation_chain_selects_S2` passes
  `#print axioms` cleanly); only the cited surface-classification theorem is not re-proven here.
  That is a precise description, not a retreat — and it is exactly what §"central claim" says.

- **What was developed beyond the original plan:** π₁(S²)=0 looked like the most likely casualty — a candidate to present as cited rather than machine-verified. It is
  now **machine-verified** — a complete Seifert–van Kampen development (the truncate-split
  reparametrization lemma, the subdivision/telescoping induction, and the S² application) was
  written from scratch, since Mathlib has neither van Kampen nor π₁(Sⁿ). The only remaining
  premise is the surface classification (uniqueness), which is appropriately left as the cited
  `C`, matching the paper.

In short: the artifact verifies the chain's structure and proves all the achievable mathematics —
including π₁(S²)=0 — with the surface classification occupying exactly the cited-`C` role the paper
already assigns it. The paper should add the precision above; it should **not** soften its
uniqueness/minimality claim to bare satisfiability.
