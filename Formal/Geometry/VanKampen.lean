/-
  Seifert–van Kampen, the simply-connected corollary.  [IN DEVELOPMENT]

  Goal: if `X = U ∪ V` with `U`, `V` open and simply connected and `U ∩ V` path-connected
  (and nonempty), then `X` is simply connected. Applied in `SimplyConnectedS2` to the
  stereographic cover of S².

  Not in Mathlib (the only consumer of the subdivision lemma is covering-space lifting).
  Built from `exists_monotone_Icc_subset_open_cover_unitInterval` (Lebesgue subdivision of
  a loop) plus the path-homotopy algebra.

  This file is developed bottom-up; it is wired into the build only once complete.
-/

import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.UnitInterval
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace PIE.VanKampen

open scoped unitInterval
open Set unitInterval

/-! ## Truncate-splitting

The crux algebraic lemma, not in Mathlib: a sub-path of `γ` over `[0,t]` is path-homotopic
to the concatenation of its restrictions over `[0,s]` and `[s,t]`. Proven by the explicit
reparametrization `f u = min(2u,s)` for `u ≤ ½`, `max(2u-1,s)` for `u ≥ ½`. -/

/-- The reparametrization realizing the truncate split, as a real-valued function. -/
noncomputable def splitFun (s : ℝ) (u : ℝ) : ℝ :=
  if u ≤ 1/2 then min (2 * u) s else max (2 * u - 1) s

theorem splitFun_mem (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {u : ℝ} (hu : u ∈ I) :
    splitFun s u ∈ I := by
  obtain ⟨hu0, hu1⟩ := hu
  unfold splitFun
  split_ifs with h
  · constructor
    · exact le_min (by linarith) hs0
    · exact (min_le_right _ _).trans hs1
  · constructor
    · exact le_max_of_le_right hs0
    · exact max_le (by linarith) hs1

/-- The reparametrization as a self-map of the unit interval. -/
noncomputable def splitReparam (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : I) : I :=
  ⟨splitFun s u, splitFun_mem s hs0 hs1 u.2⟩

theorem continuous_splitReparam (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Continuous (splitReparam s hs0 hs1) := by
  have hcont : Continuous (splitFun s) := by
    unfold splitFun
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    rw [hx]
    norm_num [min_eq_right hs1, max_eq_right hs0]
  exact Continuous.subtype_mk (hcont.comp continuous_subtype_val) _

theorem splitReparam_zero (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    splitReparam s hs0 hs1 0 = 0 := by
  apply Subtype.ext
  simp only [splitReparam, splitFun, Set.Icc.coe_zero]
  rw [if_pos (by norm_num)]
  simp [hs0]

theorem splitReparam_one (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    splitReparam s hs0 hs1 1 = 1 := by
  apply Subtype.ext
  simp only [splitReparam, splitFun, Set.Icc.coe_one]
  rw [if_neg (by norm_num)]
  rw [show (2 : ℝ) * 1 - 1 = 1 by ring, max_eq_left hs1]

/-- **Truncate-splitting** (not in Mathlib). The restriction of `γ` to `[0,t]` is
    path-homotopic to the concatenation of its restrictions to `[0,s]` and `[s,t]`. -/
theorem truncate_split {X : Type*} [TopologicalSpace X] {a b : X} (γ : Path a b)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    (γ.truncateOfLE (hs0.trans hst)).Homotopic
      ((γ.truncateOfLE hs0).trans (γ.truncateOfLE hst)) := by
  have hs1 : s ≤ 1 := hst.trans ht1
  have hrep : (γ.truncateOfLE (hs0.trans hst)).reparam (splitReparam s hs0 hs1)
      (continuous_splitReparam s hs0 hs1) (splitReparam_zero s hs0 hs1)
      (splitReparam_one s hs0 hs1)
      = (γ.truncateOfLE hs0).trans (γ.truncateOfLE hst) := by
    ext u
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := u.2.1
    simp only [Path.coe_reparam, Function.comp_apply, splitReparam, Path.truncateOfLE,
      Path.cast_coe, Path.trans_apply, Path.truncate, Path.coe_mk_mk]
    by_cases h : (u : ℝ) ≤ 1 / 2
    · rw [dif_pos h]
      simp only [splitFun, if_pos h]
      rw [max_eq_left (le_min (by linarith) hs0),
        min_eq_left ((min_le_right _ _).trans hst), max_eq_left (by linarith)]
    · rw [dif_neg h]
      simp only [splitFun, if_neg h]
      rw [max_eq_left (le_max_of_le_right hs0)]
  rw [← hrep]
  exact ⟨Path.Homotopy.reparam _ _ _ _ _⟩

/-- Right-cancellation in the fundamental groupoid: if `p · q⁻¹` is nullhomotopic then
    `p` and `q` are path-homotopic. Pure path-homotopy algebra. -/
theorem homotopic_of_trans_symm {X : Type*} [TopologicalSpace X] {x y : X} {p q : Path x y}
    (h : (p.trans q.symm).Homotopic (Path.refl x)) : p.Homotopic q := by
  have h1 : p.Homotopic (p.trans (Path.refl y)) := ⟨(Path.Homotopy.transRefl p).symm⟩
  have h2 : (p.trans (Path.refl y)).Homotopic (p.trans (q.symm.trans q)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl p) ⟨Path.Homotopy.reflSymmTrans q⟩
  have h3 : (p.trans (q.symm.trans q)).Homotopic ((p.trans q.symm).trans q) :=
    ⟨(Path.Homotopy.transAssoc p q.symm q).symm⟩
  have h4 : ((p.trans q.symm).trans q).Homotopic ((Path.refl x).trans q) :=
    Path.Homotopic.hcomp h (Path.Homotopic.refl q)
  have h5 : ((Path.refl x).trans q).Homotopic q := ⟨Path.Homotopy.reflTrans q⟩
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Left-cancellation in the fundamental groupoid. -/
theorem homotopic_left_cancel {X : Type*} [TopologicalSpace X] {x₀ x₁ x₂ : X} (α : Path x₀ x₁)
    {p q : Path x₁ x₂} (h : (α.trans p).Homotopic (α.trans q)) : p.Homotopic q := by
  have e1 : p.Homotopic ((Path.refl x₁).trans p) := ⟨(Path.Homotopy.reflTrans p).symm⟩
  have e2 : ((Path.refl x₁).trans p).Homotopic ((α.symm.trans α).trans p) :=
    Path.Homotopic.hcomp ⟨Path.Homotopy.reflSymmTrans α⟩ (Path.Homotopic.refl p)
  have e3 : ((α.symm.trans α).trans p).Homotopic (α.symm.trans (α.trans p)) :=
    ⟨Path.Homotopy.transAssoc α.symm α p⟩
  have e4 : (α.symm.trans (α.trans p)).Homotopic (α.symm.trans (α.trans q)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl α.symm) h
  have e5 : (α.symm.trans (α.trans q)).Homotopic ((α.symm.trans α).trans q) :=
    ⟨(Path.Homotopy.transAssoc α.symm α q).symm⟩
  have e6 : ((α.symm.trans α).trans q).Homotopic ((Path.refl x₁).trans q) :=
    Path.Homotopic.hcomp ⟨(Path.Homotopy.reflSymmTrans α).symm⟩ (Path.Homotopic.refl q)
  have e7 : ((Path.refl x₁).trans q).Homotopic q := ⟨Path.Homotopy.reflTrans q⟩
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7)))))

/-- **A loop whose image lies in a simply-connected subset is nullhomotopic.** The loop
    lifts to a loop in the subspace, which is nullhomotopic there (simple connectivity);
    pushing the nullhomotopy forward along the inclusion gives the result in `X`. -/
theorem nullhomotopic_of_mem {X : Type*} [TopologicalSpace X]
    {s : Set X} [hs : SimplyConnectedSpace s] {x₀ : X} (hx₀ : x₀ ∈ s)
    (γ : Path x₀ x₀) (hγ : ∀ t, γ t ∈ s) :
    γ.Homotopic (Path.refl x₀) := by
  -- Lift `γ` to a loop in the subspace `s`.
  let γ' : Path (⟨x₀, hx₀⟩ : s) ⟨x₀, hx₀⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  -- It is nullhomotopic in `s`.
  have h' : γ'.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic γ' (Path.refl _)
  -- Push forward along the inclusion `s ↪ X`.
  let incl : C(s, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmap := h'.map (f := incl)
  -- The pushed-forward paths are `γ` and `refl x₀`.
  have e1 : γ'.map incl.continuous = γ := by ext t; rfl
  have e2 : (Path.refl (⟨x₀, hx₀⟩ : s)).map incl.continuous = Path.refl x₀ := by ext t; rfl
  rwa [e1, e2] at hmap

/-- If every value of `p` and of `q` lies in `F`, so does every value of `p.trans q`. -/
theorem mem_of_mem_trans {X : Type*} [TopologicalSpace X] {a b c : X} {F : Set X}
    {p : Path a b} {q : Path b c} (hp : ∀ s, p s ∈ F) (hq : ∀ s, q s ∈ F) (s : I) :
    (p.trans q) s ∈ F := by
  rw [Path.trans_apply]; split_ifs
  · exact hp _
  · exact hq _

/-! ## Seifert–van Kampen, the simply-connected corollary -/

/-- The core: a loop based in `U ∩ V` is nullhomotopic, given `X = U ∪ V` with `U`, `V`
    open and simply connected and `U ∩ V` path-connected. -/
theorem loop_nullhomotopic {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hUo : IsOpen U) (hVo : IsOpen V) (hcov : U ∪ V = Set.univ)
    (hUsc : SimplyConnectedSpace U) (hVsc : SimplyConnectedSpace V)
    (hUV : IsPathConnected (U ∩ V)) {x₀ : X} (hx₀ : x₀ ∈ U ∩ V)
    (γ : Path x₀ x₀) : γ.Homotopic (Path.refl x₀) := by
  classical
  haveI := hUsc; haveI := hVsc
  -- the two cover sets as a `Bool`-indexed family
  set Sset : Bool → Set X := fun c => cond c U V with hSdef
  have hSopen : ∀ c, IsOpen (Sset c) := by intro c; cases c <;> simpa [hSdef]
  have hSsc : ∀ c, SimplyConnectedSpace (Sset c) := by
    intro c; cases c
    · exact hVsc
    · exact hUsc
  have hUVS : ∀ c, U ∩ V ⊆ Sset c := by
    intro c; cases c
    · exact Set.inter_subset_right
    · exact Set.inter_subset_left
  have hx₀S : ∀ c, x₀ ∈ Sset c := fun c => hUVS c hx₀
  -- preimage cover of the unit interval
  have hcovOpen : ∀ c, IsOpen (γ ⁻¹' Sset c) := fun c => (hSopen c).preimage γ.continuous
  have hcovUniv : (Set.univ : Set I) ⊆ ⋃ c, γ ⁻¹' Sset c := by
    intro x _
    have hx : γ x ∈ U ∪ V := by rw [hcov]; trivial
    rcases hx with h | h
    · exact Set.mem_iUnion.2 ⟨true, h⟩
    · exact Set.mem_iUnion.2 ⟨false, h⟩
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hcovOpen hcovUniv
  -- which set contains piece `n`
  let b : ℕ → Bool := fun n => (hsub n).choose
  have hb : ∀ n, Set.Icc (t n) (t (n + 1)) ⊆ γ ⁻¹' Sset (b n) := fun n => (hsub n).choose_spec
  have hpiece : ∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)), γ s ∈ Sset (b n) := fun n s hs => hb n hs
  -- vertices
  set v : ℕ → X := fun n => γ.extend (t n) with hvdef
  have hv_eq : ∀ n, v n = γ (t n) := fun n => γ.extend_extends' (t n)
  have hv0x : v 0 = x₀ := by
    rw [hvdef]; change γ.extend ↑(t 0) = x₀; rw [ht0]; simp
  -- the set the connecting path to vertex `n` lives in
  let cset : ℕ → Set X := fun n => match n with
    | 0 => U ∩ V
    | (m + 1) => Sset (b m) ∩ Sset (b (m + 1))
  have hcsetSub : ∀ n, cset n ⊆ Sset (b n) := by
    intro n; cases n with
    | zero => exact hUVS _
    | succ m => exact Set.inter_subset_right
  have hcsetSub' : ∀ n, cset (n + 1) ⊆ Sset (b n) := fun n => Set.inter_subset_left
  have hcsetPC : ∀ n, IsPathConnected (cset n) := by
    intro n; cases n with
    | zero => exact hUV
    | succ m =>
      by_cases h : b m = b (m + 1)
      · change IsPathConnected (Sset (b m) ∩ Sset (b (m + 1)))
        rw [h, Set.inter_self]
        haveI := hSsc (b (m + 1))
        exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
      · change IsPathConnected (Sset (b m) ∩ Sset (b (m + 1)))
        have : Sset (b m) ∩ Sset (b (m + 1)) = U ∩ V := by
          cases hbm : b m <;> cases hbm1 : b (m + 1) <;>
            simp_all [Set.inter_comm]
        rw [this]; exact hUV
  have hx₀cset : ∀ n, x₀ ∈ cset n := by
    intro n; cases n with
    | zero => exact hx₀
    | succ m => exact ⟨hx₀S _, hx₀S _⟩
  have hvcset : ∀ n, v n ∈ cset n := by
    intro n; cases n with
    | zero => rw [hv0x]; exact hx₀
    | succ m =>
      rw [hv_eq]
      exact ⟨hpiece m _ (Set.mem_Icc.2 ⟨htmono (Nat.le_succ m), le_refl _⟩),
        hpiece (m + 1) _ (Set.mem_Icc.2 ⟨le_refl _, htmono (Nat.le_succ (m + 1))⟩)⟩
  -- basepoint as `γ.extend 0` (= x₀), matching the truncate source
  set p₀ : X := γ.extend 0 with hp0def
  have hp0x : p₀ = x₀ := γ.extend_zero
  have hv0 : v 0 = p₀ := hv0x.trans hp0x.symm
  have hp0cset : ∀ n, p₀ ∈ cset n := fun n => by rw [hp0x]; exact hx₀cset n
  -- the connecting paths: `conn 0` is constant; later ones via path-connectedness
  let conn : ∀ n, Path p₀ (v n) := fun n => match n with
    | 0 => (Path.refl p₀).cast rfl hv0
    | (m + 1) =>
      ((hcsetPC (m + 1)).joinedIn p₀ (hp0cset (m + 1)) (v (m + 1)) (hvcset (m + 1))).somePath
  have hconnMem : ∀ n, ∀ s, conn n s ∈ cset n := by
    intro n; cases n with
    | zero =>
      intro s
      change ((Path.refl p₀).cast rfl hv0) s ∈ cset 0
      rw [Path.cast_coe]; exact hp0cset 0
    | succ m => intro s
                exact ((hcsetPC (m + 1)).joinedIn p₀ (hp0cset (m + 1)) (v (m + 1))
                  (hvcset (m + 1))).somePath_mem s
  -- piece `n` of `γ`, as a path between consecutive vertices, lies in `Sset (b n)`
  have hpieceMem : ∀ n, ∀ s, (γ.truncateOfLE (htmono (Nat.le_succ n))) s ∈ Sset (b n) := by
    intro n s
    have hr1 : (↑(t n) : ℝ) ≤ min (max ↑s ↑(t n)) ↑(t (n + 1)) :=
      le_min (le_max_right _ _) (htmono (Nat.le_succ n))
    have hr2 : min (max ↑s ↑(t n)) ↑(t (n + 1)) ≤ ↑(t (n + 1)) := min_le_right _ _
    have hrI : min (max ↑s ↑(t n)) ↑(t (n + 1)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (t n).2.1 hr1, le_trans hr2 (t (n + 1)).2.2⟩
    have hval : (γ.truncateOfLE (htmono (Nat.le_succ n))) s
        = γ ⟨min (max ↑s ↑(t n)) ↑(t (n + 1)), hrI⟩ := by
      simp only [Path.truncateOfLE, Path.cast_coe, Path.truncate, Path.coe_mk_mk]
      exact γ.extend_extends' ⟨_, hrI⟩
    rw [hval]
    exact hpiece n _ (Set.mem_Icc.2 ⟨hr1, hr2⟩)
  -- main induction: `truncate 0 (t n) ≃ conn n`
  have key : ∀ n, (γ.truncateOfLE (t n).2.1).Homotopic (conn n) := by
    intro n; induction n with
    | zero =>
      have heq : (γ.truncateOfLE (t 0).2.1) = conn 0 := by
        ext s
        change (γ.truncate 0 ↑(t 0)) s = ((Path.refl p₀).cast rfl hv0) s
        rw [Path.cast_coe]
        simp only [Path.truncate, Path.coe_mk_mk]
        rw [show (↑(t 0) : ℝ) = 0 from by rw [ht0]; simp,
          max_eq_left s.2.1, min_eq_right s.2.1]
        rfl
      rw [heq]
    | succ m ih =>
      have hsplit : (γ.truncateOfLE (t (m + 1)).2.1).Homotopic
          ((γ.truncateOfLE (t m).2.1).trans (γ.truncateOfLE (htmono (Nat.le_succ m)))) :=
        truncate_split γ (t m).2.1 (htmono (Nat.le_succ m)) (t (m + 1)).2.2
      have h2 := Path.Homotopic.hcomp ih
        (Path.Homotopic.refl (γ.truncateOfLE (htmono (Nat.le_succ m))))
      -- the loop `(conn m · piece) · (conn (m+1))⁻¹` lies in `Sset (b m)`
      have hp0Sset : p₀ ∈ Sset (b m) := by rw [hp0x]; exact hx₀S (b m)
      have hloopMem : ∀ s,
          (((conn m).trans (γ.truncateOfLE (htmono (Nat.le_succ m)))).trans
            (conn (m + 1)).symm) s ∈ Sset (b m) := by
        refine mem_of_mem_trans (mem_of_mem_trans ?_ (hpieceMem m)) ?_
        · exact fun s => hcsetSub m (hconnMem m s)
        · intro s; rw [Path.symm_apply]; exact hcsetSub' m (hconnMem (m + 1) _)
      haveI := hSsc (b m)
      have hnull := nullhomotopic_of_mem hp0Sset
        (((conn m).trans (γ.truncateOfLE (htmono (Nat.le_succ m)))).trans (conn (m + 1)).symm)
        hloopMem
      have hcancel := homotopic_of_trans_symm hnull
      exact (hsplit.trans h2).trans hcancel
  -- extraction: at `t N = 1`, the truncate is `γ` and `conn N` is a loop in a simply-connected set
  have hN0 : N ≠ 0 := by
    intro h
    have h1 : t 0 = 1 := h ▸ hN N (le_refl N)
    rw [ht0] at h1; exact zero_ne_one h1
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have htN1 : t (M + 1) = 1 := hN (M + 1) (le_refl (M + 1))
  have hvMx : v (M + 1) = x₀ := by
    rw [hvdef]; change γ.extend ↑(t (M + 1)) = x₀
    rw [htN1]; simp
  haveI := hSsc (b M)
  have keyc := (key (M + 1)).pathCast hp0x.symm hvMx.symm
  have hTeq : (γ.truncateOfLE (t (M + 1)).2.1).cast hp0x.symm hvMx.symm = γ := by
    ext s
    simp only [Path.cast_coe, Path.truncateOfLE, Path.truncate, Path.coe_mk_mk]
    rw [show (↑(t (M + 1)) : ℝ) = 1 from by rw [htN1]; simp, max_eq_left s.2.1,
      min_eq_left s.2.2]
    exact γ.extend_extends' s
  have hConnNull : ((conn (M + 1)).cast hp0x.symm hvMx.symm).Homotopic (Path.refl x₀) := by
    apply nullhomotopic_of_mem (hx₀S (b M))
    intro s; rw [Path.cast_coe]; exact hcsetSub' M (hconnMem (M + 1) s)
  rw [← hTeq]
  exact keyc.trans hConnNull

/-- **Seifert–van Kampen, simply-connected corollary.** If `X = U ∪ V` with `U`, `V` open
    and simply connected and `U ∩ V` path-connected, then `X` is simply connected. -/
theorem simplyConnected_of_cover {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hUo : IsOpen U) (hVo : IsOpen V) (hcov : U ∪ V = Set.univ)
    (hUsc : SimplyConnectedSpace U) (hVsc : SimplyConnectedSpace V)
    (hUV : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  haveI := hUsc; haveI := hVsc
  obtain ⟨x₀, hx₀⟩ := hUV.nonempty
  have hUpc : IsPathConnected U := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hVpc : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hXpc : PathConnectedSpace X := by
    rw [pathConnectedSpace_iff_univ, ← hcov]
    exact hUpc.union hVpc hUV.nonempty
  haveI := hXpc
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨hXpc, fun x y => ⟨fun a b => ?_⟩⟩
  refine Quotient.inductionOn₂ a b (fun p q => ?_)
  apply Quotient.sound
  -- conjugate the loop `p · q⁻¹` to the basepoint `x₀ ∈ U ∩ V`, where it is nullhomotopic
  let α : Path x₀ x := PathConnectedSpace.somePath x₀ x
  let L : Path x x := p.trans q.symm
  have hconj : (α.trans (L.trans α.symm)).Homotopic (Path.refl x₀) :=
    loop_nullhomotopic hUo hVo hcov hUsc hVsc hUV hx₀ _
  have hassoc : ((α.trans L).trans α.symm).Homotopic (α.trans (L.trans α.symm)) :=
    ⟨Path.Homotopy.transAssoc α L α.symm⟩
  have hconj2 : ((α.trans L).trans α.symm).Homotopic (Path.refl x₀) := hassoc.trans hconj
  have hαL : (α.trans L).Homotopic α := homotopic_of_trans_symm hconj2
  have hLnull : L.Homotopic (Path.refl x) :=
    homotopic_left_cancel α (hαL.trans ⟨(Path.Homotopy.transRefl α).symm⟩)
  exact homotopic_of_trans_symm hLnull

end PIE.VanKampen
