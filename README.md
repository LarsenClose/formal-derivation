# formal-derivation

Lean 4 formalization of the derivation chain from *Phase-Indexed Epistemology* (Close, 2026).

**Lean 4.28.0 / Mathlib v4.28.0 · zero custom axioms · zero `sorry`/`admit`/`native_decide` · 47 theorems**

Every top-level theorem passes the objective acceptance test: `#print axioms <name>`
lists only the three Lean standard-library axioms (`propext`, `Classical.choice`,
`Quot.sound`) — no axiom defined in this project. Several theorems use no axioms at all.

This artifact replaces an earlier version that axiomatized its argument (117 custom
axioms, 17 `sorry`, 2 `admit`) and faked its central claims (e.g. `simply_connected_prop : Prop`
discharged by `True`; a `Nonempty A → Nonempty B` "derivation"). None of that survives.
What remains is small, honest, and load-bearing.

---

## What is proven outright (from Mathlib or developed here)

**Computation — the universal-computation threshold** (`Formal/Computation/`)
- `closure_is_a_theorem`, `self_reference_with_return` — Kleene's recursion theorem
  (`Nat.Partrec.Code.fixed_point`): the paper's "closure is a *theorem* at the
  universal-computation threshold; self-reference with return is not an assumption."
- `type0_strictly_exceeds_decidable` — the halting set is recognizable at Type 0
  (recursively enumerable) but **not decidable** (`ComputablePred.halting_problem`).
  Since every regular/context-free/context-sensitive language is decidable, the
  recursion theorem and undecidability are co-located at Type 0 and at no level below.
  (The r.e.-but-undecidable separation is proven; "lower classes are decidable" is the
  standard classical fact, cited not re-derived.)

**Geometry — S² satisfies the constraints; dimension 1 fails** (`Formal/Geometry/`)
- `S2_compact`, `S2_connected`, `S2_pathConnected`, `S2_boundaryless` — S² is compact,
  connected, path-connected, and has empty manifold boundary (`isCompact_sphere`,
  `isConnected_sphere`, `isPathConnected_sphere`, boundaryless self-model).
- `S1_not_simplyConnected` — **developed from scratch** (this is a Mathlib TODO): the
  1-sphere `ℝ/ℤ` is not simply connected. Via the covering `ℝ → ℝ/ℤ`, the once-around
  loop lifts to a path ending at `1`, the constant loop to `0`; homotopic loops have
  equal lift endpoints, so they are not homotopic. This is the paper's dimension-1
  exclusion ("loops that wind once around cannot contract"), made a theorem.
- `S2_simplyConnected` — **π₁(S²) = 0, developed from scratch** (also a Mathlib TODO).
  The full **Seifert–van Kampen simply-connected corollary** is built in
  `Formal/Geometry/VanKampen.lean` (`simplyConnected_of_cover`): the key truncate-split
  reparametrization lemma (not in Mathlib), the Lebesgue subdivision + telescoping
  induction killing each loop-piece in a simply-connected open, and the basepoint
  conjugation. It is then applied to the stereographic cover `S² = (S²∖{v}) ∪ (S²∖{-v})`,
  two copies of `ℝ²` with path-connected overlap. This is the paper's dimension-2
  *achievement* — S² satisfies the simple-connectivity constraint, proven, not assumed.

**Phase-indexing structures** (`Formal/PhaseIndex/Core.lean`)
- `depth_not_total`, `spine_total` — integrative depth is a genuine *partial* order
  (incomparable perspectives exist) with the derivation chain as a totally-ordered spine.
- `closes_iff_no_failure`, `failure_modes_distinct`, `*_no_closure` — the three failure
  modes (Globalization, Instrumentalization, Flattening) as closure-failures: each is an
  absence of closure (the Augustine/privation reading), closure is exactly their joint
  absence, and the three are genuinely distinct.
- `verdict_independent`, `phaseLocked_not_phaseInvariant` — phase-invariance of validity
  conditions: a phase-invariant proposition is verified identically from every phase, and
  phase-invariance is a substantive property distinct from phase-locking.

**The capstone** (`Formal/Geometry/MinimalCarrier.lean`)
- `derivation_chain_selects_S2` — the chain stated with **every step's status explicit**:
  given the philosophical premises and the two classical theorems below, the proven
  mathematical tail (dimension-1 exclusion, dimension-2 achievement) selects S².

## What is carried as an explicit premise (honest, not axiomatized, not stubbed)

These are hypotheses theorems quantify over — they appear in no `#print axioms` output
because a hypothesis is not an axiom. None is a custom `axiom`; none is a `True`-stub.

- **The philosophical steps 1→4** (`ChainPremises`): "there is" → recognition → mutual
  determination → reflexive stability. These are *not* mathematical theorems — the paper
  labels them "structural analysis" / "Plotinian analysis" / "entailment", never
  "theorem". Carried as abstract propositions with their entailment links; we prove the
  chain *composes* (`reaches_reflexive_stability`).
- **Surface classification** (`SurfaceClassification`): every compact connected simply
  connected 2-manifold without boundary is homeomorphic to S². A research-grade classical
  theorem not in Mathlib. The paper's §"central claim" already lists "the classification
  theorem for compact surfaces" among the validity conditions `C`; this artifact encodes
  that exact statement as a named premise and proves uniqueness *from* it. This is the
  **only** mathematical premise — π₁(S²)=0 and the dimension-1 exclusion are now proven.

## What was cut (the paper invokes none of it)

Deleted wholesale: `Schwarzschild/` (general relativity), `RF/` (Maxwell, antenna, MIMO,
impedance), `Network/`, `Stack/` (crypto, kernel), the `GroundState/` categorical A1–A7
axioms, the Lefschetz/Euler "bridge", the Gauss–Bonnet/curvature axioms (Mathlib has no
Riemannian curvature; this is downstream "Power Tools", not part of grounding the depth
metric), and the decorative Chomsky enum-arithmetic. ≈80 of the old axioms lived here.

---

## Build

```
lake exe cache get   # fetch prebuilt Mathlib oleans
lake build
```

## Verify the acceptance test

```lean
import Formal
#print axioms PIE.Geometry.derivation_chain_selects_S2
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

See `REPORT.md` for the full accounting (kept vs deleted, proven vs developed vs carried)
and `AXIOMS.md` for the axiom/premise inventory.
