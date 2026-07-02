/-
  S² satisfies the geometric constraints.

  The paper's derivation chain lands on S² as the minimal geometric carrier.
  This file establishes — outright, from Mathlib, with zero custom axioms — that
  S² *satisfies* the topological constraints the chain imposes:

      compact, connected, path-connected, nonempty, and (separately) boundaryless.

  Simple connectivity (π₁ = 0) is developed in `Formal.Geometry.SimplyConnectedS2`;
  the dimension-1 exclusion (S¹ is not simply connected) in `Formal.Geometry.Circle`; and the
  minimality/uniqueness assembly in `Formal.Geometry.MinimalCarrier`.

  Nothing here is axiomatized. The Gaussian-curvature / Gauss-Bonnet material of
  the paper's §"Power Tools" requires Riemannian curvature and integration that
  Mathlib does not yet carry; it is downstream of grounding the depth metric and
  is deliberately out of scope here rather than faked.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Normed.Module.Connected

namespace PIE.Geometry

open scoped Manifold

noncomputable section

/-- Euclidean 3-space, the ambient space of S². -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit 2-sphere in ℝ³. Reducible so the Mathlib manifold instances on
    `Metric.sphere 0 1` resolve through the name. -/
abbrev S2 : Set E3 := Metric.sphere 0 1

/-- Required by Mathlib's sphere manifold instance: `finrank ℝ E3 = 2 + 1`. -/
instance factFinrank : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- `Module.rank` of E3 exceeds 1 — the hypothesis Mathlib's sphere
    connectivity lemmas require (a sphere is connected in dimension ≥ 2). -/
theorem rank_E3_gt_one : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

/-- Membership: `p ∈ S² ↔ ‖p‖ = 1`. -/
theorem mem_S2_iff (p : E3) : p ∈ S2 ↔ ‖p‖ = 1 := by
  simp [S2]

/-- S² is nonempty. -/
theorem S2_nonempty : Set.Nonempty S2 :=
  ⟨EuclideanSpace.single (0 : Fin 3) 1, by
    simp [S2, EuclideanSpace.norm_single]⟩

/-- **S² is compact.** (`isCompact_sphere`.) -/
theorem S2_compact : IsCompact S2 :=
  isCompact_sphere 0 1

/-- **S² is connected.** (Sphere in dimension ≥ 2.) -/
theorem S2_connected : IsConnected S2 :=
  isConnected_sphere rank_E3_gt_one 0 (by norm_num : (0 : ℝ) ≤ 1)

/-- **S² is path-connected.** (Sphere in dimension ≥ 2.) -/
theorem S2_pathConnected : IsPathConnected S2 :=
  isPathConnected_sphere rank_E3_gt_one 0 (by norm_num : (0 : ℝ) ≤ 1)

/-- **S² has no boundary.** As a smooth manifold S² is modelled on the boundaryless
    self-model `𝓡 2`, so its manifold boundary is empty. This is the paper's
    "without boundary" constraint: there is "no edge at which to stop." -/
theorem S2_boundaryless : (𝓡 2).boundary S2 = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

end

end PIE.Geometry
