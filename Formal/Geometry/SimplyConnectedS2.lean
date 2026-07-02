/-
  π₁(S²) = 0 — S² is simply connected.

  Not in Mathlib (π₁(Sⁿ) is a Mathlib TODO). Developed here via the Seifert–van Kampen
  corollary (`Formal.Geometry.VanKampen.simplyConnected_of_cover`) applied to the
  stereographic cover:

    S² = U ∪ V,   U = S²∖{v},  V = S²∖{-v},

  where each of U, V is homeomorphic (stereographic projection) to ℝ², hence simply
  connected, and U ∩ V = S²∖{v,-v} is path-connected (it is the image of ℝ²∖{pt}).
-/

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Formal.Geometry.Sphere
import Formal.Geometry.VanKampen

namespace PIE.Geometry

open Metric

/-- The stereographic homeomorphism `S²∖{v} ≃ₜ ℝ²`. -/
noncomputable def hemisphereHomeo (v : sphere (0 : E3) 1) :
    ({v}ᶜ : Set (sphere (0 : E3) 1)) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (Homeomorph.setCongr (stereographic'_source v).symm).trans <|
    (stereographic' 2 v).toHomeomorphSourceTarget.trans <|
      (Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)

/-- `EuclideanSpace ℝ (Fin 2)` is simply connected (a real topological vector space, hence
    contractible). -/
example : SimplyConnectedSpace (EuclideanSpace ℝ (Fin 2)) := inferInstance

/-- **A hemisphere is simply connected** (`S²∖{v} ≃ₜ ℝ²`). -/
theorem hemisphere_simplyConnected (v : sphere (0 : E3) 1) :
    SimplyConnectedSpace ({v}ᶜ : Set (sphere (0 : E3) 1)) :=
  ((hemisphereHomeo v).toHomotopyEquiv.simplyConnectedSpace_iff).mpr inferInstance

/-- The antipode of a point of the sphere. -/
noncomputable def antipode (v : sphere (0 : E3) 1) : sphere (0 : E3) 1 :=
  ⟨-(v : E3), by
    rw [mem_sphere_zero_iff_norm, norm_neg, ← mem_sphere_zero_iff_norm]; exact v.2⟩

theorem antipode_ne (v : sphere (0 : E3) 1) : v ≠ antipode v := by
  intro h
  have hvv : (v : E3) = -(v : E3) := congrArg Subtype.val h
  have h0 : (v : E3) + (v : E3) = 0 := by nth_rewrite 2 [hvv]; rw [add_neg_cancel]
  rw [← two_smul ℝ] at h0
  have hv0 : (v : E3) = 0 := by
    rcases smul_eq_zero.mp h0 with h2 | h2
    · norm_num at h2
    · exact h2
  have hnorm : ‖(v : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  rw [hv0, norm_zero] at hnorm; norm_num at hnorm

/-- **π₁(S²) = 0.** The 2-sphere is simply connected. -/
theorem S2_simplyConnected :
    SimplyConnectedSpace (sphere (0 : E3) 1) := by
  -- pick a point and its antipode; cover S² by the two hemispheres
  set v : sphere (0 : E3) 1 := ⟨EuclideanSpace.single (0 : Fin 3) 1, by
    simp [EuclideanSpace.norm_single]⟩ with hv
  set w := antipode v with hw
  have hvw : v ≠ w := antipode_ne v
  -- the cover
  refine VanKampen.simplyConnected_of_cover (U := {v}ᶜ) (V := {w}ᶜ)
    (isOpen_compl_singleton) (isOpen_compl_singleton) ?_ (hemisphere_simplyConnected v)
    (hemisphere_simplyConnected w) ?_
  · -- U ∪ V = univ
    rw [← Set.compl_inter, Set.eq_univ_iff_forall]
    intro x hx
    rw [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_singleton_iff] at hx
    exact hvw (hx.1.symm.trans hx.2)
  · -- U ∩ V = {v,w}ᶜ is path-connected: it is the image of ℝ²∖{pt}
    have hwmem : w ∈ ({v}ᶜ : Set (sphere (0 : E3) 1)) := fun h => hvw (h.symm ▸ rfl)
    set e := hemisphereHomeo v with he
    set p : EuclideanSpace ℝ (Fin 2) := e ⟨w, hwmem⟩ with hp
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    have hpc : IsPathConnected (({p}ᶜ : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isPathConnected_compl_singleton_of_one_lt_rank hrank p
    -- map `{p}ᶜ` into the sphere via `Subtype.val ∘ e.symm`
    let f : EuclideanSpace ℝ (Fin 2) → sphere (0 : E3) 1 := fun z => (e.symm z : sphere (0 : E3) 1)
    have hf : Continuous f := continuous_subtype_val.comp e.symm.continuous
    have himg : f '' ({p}ᶜ) = {v}ᶜ ∩ {w}ᶜ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(e.symm z).2, ?_⟩
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hfw
        apply hz
        rw [Set.mem_singleton_iff, hp]
        have hz' : e.symm z = ⟨w, hwmem⟩ := Subtype.ext hfw
        rw [← hz', e.apply_symm_apply]
      · rintro ⟨hyv, hyw⟩
        refine ⟨e ⟨y, hyv⟩, ?_, ?_⟩
        · rw [Set.mem_compl_iff, Set.mem_singleton_iff, hp]
          intro hep
          apply hyw
          rw [Set.mem_singleton_iff]
          exact congrArg Subtype.val (e.injective hep)
        · change (e.symm (e ⟨y, hyv⟩) : sphere (0 : E3) 1) = y
          rw [e.symm_apply_apply]
    rw [← himg]
    exact hpc.image hf

end PIE.Geometry
