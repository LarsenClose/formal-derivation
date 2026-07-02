/-
  Dimension 1 fails: S¹ is not simply connected.

  Paper, §"The Minimal Geometric Carrier":

    "Dimension 1 admits no compact simply connected manifold without boundary —
     the circle S¹ fails because π₁(S¹) = ℤ, meaning loops that wind once around
     cannot contract to a point, and the constraints are unsatisfiable."

  The load-bearing fact for the dimension-minimality argument is that the 1-sphere
  is *not* simply connected. We develop it here from Mathlib's covering-space
  machinery — it is not in Mathlib (π₁(Sⁿ) is an explicit TODO in
  `Mathlib/Topology/Homotopy/HomotopyGroup.lean`).

  Model: the standard circle `AddCircle (1 : ℝ) = ℝ / ℤ`, with the universal
  covering `(↑) : ℝ → AddCircle 1`. The once-around loop (image of the unit
  interval `0 → 1` in ℝ) lifts to a path whose endpoint is `1 ≠ 0`, while the
  constant loop lifts to endpoint `0`. Homotopic loops have equal lift endpoints
  (`liftPath_apply_one_eq_of_homotopicRel`), so the two loops are *not* homotopic
  — which a simply connected space forbids.
-/

import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace PIE.Geometry

open scoped unitInterval

/-- The standard circle `ℝ / ℤ`, the model 1-sphere. -/
abbrev S1 : Type := AddCircle (1 : ℝ)

/-- The universal covering map `ℝ → ℝ/ℤ`. -/
noncomputable def circleCover : IsCoveringMap ((↑) : ℝ → S1) :=
  AddCircle.isCoveringMap_coe 1

/-- The inclusion of the unit interval into ℝ, as a continuous map. Lifts the
    once-around loop, starting at `0` and ending at `1`. -/
noncomputable def inclC : C(I, ℝ) := ⟨fun t => (t : ℝ), by fun_prop⟩

/-- The once-around loop on the circle: project the interval `0 → 1` to `ℝ/ℤ`.
    It is a loop at the basepoint `0` because `↑(1:ℝ) = 0` in `ℝ/ℤ`. -/
noncomputable def loopOnce : Path (0 : S1) 0 where
  toFun := fun t => (((t : ℝ)) : S1)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [AddCircle.coe_period]

/-- **Dimension 1 fails.** The 1-sphere `ℝ/ℤ` is not simply connected: the
    once-around loop is not homotopic to the constant loop, because their lifts
    through `ℝ → ℝ/ℤ` end at `1` and `0` respectively. -/
theorem S1_not_simplyConnected : ¬ SimplyConnectedSpace S1 := by
  intro hSC
  -- Basepoint lift conditions: both loops start at `0 = ↑(0:ℝ)`.
  have h0 : loopOnce.toContinuousMap 0 = ((↑) : ℝ → S1) (0 : ℝ) := by simp [loopOnce]
  have h1 : (Path.refl (0 : S1)).toContinuousMap 0 = ((↑) : ℝ → S1) (0 : ℝ) := by simp
  -- In a simply connected space, the two loops are homotopic rel endpoints.
  have hhom : loopOnce.toContinuousMap.HomotopicRel (Path.refl (0 : S1)).toContinuousMap {0, 1} :=
    SimplyConnectedSpace.paths_homotopic loopOnce (Path.refl 0)
  -- Homotopic loops have equal lift endpoints.
  have key := circleCover.liftPath_apply_one_eq_of_homotopicRel hhom (0 : ℝ) h0 h1
  -- The lift of the once-around loop is `inclC`, ending at `1`.
  have e1 : circleCover.liftPath loopOnce.toContinuousMap (0 : ℝ) h0 1 = (1 : ℝ) := by
    have hlift : inclC = circleCover.liftPath loopOnce.toContinuousMap (0 : ℝ) h0 := by
      rw [circleCover.eq_liftPath_iff']
      refine ⟨?_, rfl⟩
      ext t; rfl
    rw [← hlift]; rfl
  -- The lift of the constant loop is constant, ending at `0`.
  have e0 : circleCover.liftPath (Path.refl (0 : S1)).toContinuousMap (0 : ℝ) h1 1 = (0 : ℝ) := by
    have hlift : (ContinuousMap.const I (0 : ℝ)) =
        circleCover.liftPath (Path.refl (0 : S1)).toContinuousMap (0 : ℝ) h1 := by
      rw [circleCover.eq_liftPath_iff']
      refine ⟨?_, rfl⟩
      ext t; simp
    rw [← hlift]; rfl
  rw [e1, e0] at key
  exact one_ne_zero key

end PIE.Geometry
