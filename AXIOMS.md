# Axiom & Premise Inventory

## Custom axioms: none

This project declares **zero** `axiom`s. The objective acceptance test is met: for every
top-level theorem, `#print axioms <name>` lists only Lean's three standard-library axioms,
which underlie Mathlib itself:

- `propext` — propositional extensionality
- `Classical.choice` — the axiom of choice
- `Quot.sound` — soundness of quotients

Several theorems depend on no axioms at all (e.g.
`PIE.Geometry.ChainPremises.reaches_reflexive_stability`,
`PIE.PhaseIndex.spine_total`, `PIE.PhaseIndex.PIProp.verdict_independent`).

There are also **zero** occurrences of `sorry`, `admit`, or `native_decide`.

The previous version of this file inventoried 117 custom axioms. All of them are gone —
either replaced by genuine proofs, restated as explicit hypotheses (below), or deleted
along with the off-scope material they supported (GR, RF, networking, crypto/kernel, the
categorical A1–A7 ground-state axioms, Lefschetz/Euler, Gauss–Bonnet).

## Explicit premises (hypotheses, not axioms)

The derivation's irreducibly non-mathematical steps, and the two classical theorems not
yet in Mathlib, are carried as **hypotheses that theorems quantify over**. A hypothesis is
not an axiom: it adds nothing to `#print axioms`, and the conditional theorem is honest
about what it assumes. None is a `True`-stub or a trivially-inhabited placeholder.

| Premise | Form | Status |
|---|---|---|
| Philosophical steps 1→4 | `ChainPremises` (abstract props + entailment links) | Not mathematical theorems; the paper labels them "structural analysis"/"entailment". The chain is proven to *compose*. |
| Surface classification | `SurfaceClassification : Prop` (the real statement) | Research-grade classical theorem not in Mathlib. The paper's §"central claim" already lists it as a validity condition `C`. Uniqueness is proven *from* it. The **only** mathematical premise. |

**π₁(S²) = 0 is no longer a premise** — it is now proven from scratch via a full
Seifert–van Kampen development (`Formal/Geometry/VanKampen.lean`,
`Formal/Geometry/SimplyConnectedS2.lean`).

## How to re-verify

```lean
import Formal
#print axioms PIE.Geometry.derivation_chain_selects_S2
#print axioms PIE.Geometry.S1_not_simplyConnected
#print axioms PIE.Computation.closure_is_a_theorem
```

```
# zero custom axioms / sorry / admit / native_decide in the tree:
grep -rnE '^\s*axiom\b' Formal Formal.lean --include='*.lean'
grep -rnw 'sorry\|admit\|native_decide' Formal Formal.lean --include='*.lean'
```
