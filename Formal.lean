/-
  Phase-Indexed Epistemology — formal artifact.

  This library proves, with zero custom axioms, exactly and only what the paper's
  derivation chain to S² relies on: the mathematics is proven outright (from
  Mathlib or developed here), and the irreducibly-philosophical steps are carried
  as explicit named hypotheses rather than axioms. Every top-level theorem passes
  `#print axioms` with only the three standard-library axioms (propext,
  Classical.choice, Quot.sound).

  See README.md for the map of what is proven, what is developed beyond Mathlib,
  and what is carried as an explicit premise.
-/

-- Closure at the universal-computation threshold (Kleene's recursion theorem).
import Formal.Computation.Closure

-- Self-reference with return and the Type-0 separation (halting set r.e. but undecidable).
import Formal.Computation.SelfReference

-- S² satisfies the geometric constraints (compact, connected, path-connected).
import Formal.Geometry.Sphere

-- Dimension 1 fails: the 1-sphere is not simply connected.
import Formal.Geometry.Circle

-- π₁(S²) = 0: S² is simply connected (Seifert–van Kampen, developed from scratch).
import Formal.Geometry.SimplyConnectedS2

-- Phase-indexing structures: depth partial order, failure modes, phase-invariance.
import Formal.PhaseIndex.Core

-- The capstone: the chain to S², every step's status explicit.
import Formal.Geometry.MinimalCarrier
