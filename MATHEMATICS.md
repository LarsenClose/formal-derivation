# Mathematics: proven, developed, carried

What this artifact proves outright, what it develops beyond Mathlib, and what it carries
as explicit premise. Companion to `AXIOMS.md` (the axiom/premise inventory) and the
acceptance test in `README.md`.

## Proven outright from Mathlib

- Kleene's recursion theorem (`Nat.Partrec.Code.fixed_point`) — "closure is a theorem at
  the universal-computation threshold."
- The halting set is r.e. but not decidable (`ComputablePred.halting_problem_re` /
  `halting_problem`) — Type 0 strictly exceeds the decidable (lower Chomsky) classes.
- S² compact / connected / path-connected / boundaryless (`isCompact_sphere`,
  `isConnected_sphere`, `isPathConnected_sphere`, boundaryless self-model `𝓡 2`).

## Developed beyond Mathlib

- **`S1_not_simplyConnected`** — the 1-sphere is not simply connected. π₁(Sⁿ) is an
  explicit TODO in Mathlib's `HomotopyGroup.lean`; this is built from the covering-space
  machinery (`AddCircle.isCoveringMap_coe`, path lifting,
  `liftPath_apply_one_eq_of_homotopicRel`): the once-around loop lifts to `0 → 1`, the
  constant loop to `0 → 0`, so they cannot be homotopic. This is the rigorous content of
  the paper's dimension-1 exclusion.

- **`S2_simplyConnected` — π₁(S²) = 0** (also a Mathlib TODO). The full
  **Seifert–van Kampen simply-connected corollary** is developed in
  `Formal/Geometry/VanKampen.lean` (356 lines). The crux is the truncate-split
  reparametrization lemma (`truncate_split`, not in Mathlib), proven via an explicit
  piecewise reparametrization; then the Lebesgue subdivision of the loop
  (`exists_monotone_Icc_subset_open_cover_unitInterval`) with a telescoping induction
  that kills each loop-piece in a simply-connected open via connecting paths through
  `U ∩ V`; then the basepoint conjugation giving `simplyConnected_of_cover`. Applied to
  the stereographic cover `S² = (S²∖{v}) ∪ (S²∖{-v})` — two copies of `ℝ²`
  (contractible) with path-connected overlap `S²∖{v,-v}`. Mathlib has neither van Kampen
  nor π₁(Sⁿ); this development is self-contained.

## Carried as explicit hypotheses (not axioms, not stubs)

1. **Philosophical steps 1→4** (`ChainPremises`) — genuinely not mathematics; the paper
   labels them "structural analysis" / "Plotinian analysis" / "entailment". Carried as
   abstract propositions with their entailment links; the chain is proven to *compose*
   (`reaches_reflexive_stability`).
2. **Surface classification** (`SurfaceClassification`) — the only mathematical premise:
   every compact connected simply connected 2-manifold without boundary is homeomorphic
   to S². A research-grade classical theorem not in Mathlib; the paper's §"central claim"
   already lists it among the validity conditions `C`. Uniqueness is proven *from* it.

## The precise sense of "formalized"

In this artifact, "the derivation chain is formalized" means: **(a)** the mathematical
tail is proven outright — Kleene closure, the Type-0 separation, S² satisfying *all*
constraints including simple connectivity, and the dimension-1 exclusion; **(b)** the
surface classification is carried as the named validity condition `C` the paper cites;
**(c)** the philosophical steps 1→4 are carried as explicit premises. The chain's
*structure* is machine-checked end to end (`derivation_chain_selects_S2` passes
`#print axioms` cleanly); only the cited surface-classification theorem is not re-proven
here.
