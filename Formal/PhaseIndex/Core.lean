/-
  The phase-indexing structures the paper leans on.

  Three structural claims from the paper, modelled faithfully and proven about the
  models (no `True`-stubs, no decorative `: True := trivial`):

  1. **Integrative depth is a partial order** (§3.1, §"Grounding the Depth Metric"):
     some perspectives are strictly deeper, others incomparable; the derivation
     chain is a totally-ordered *spine*.

  2. **The three failure modes are closure-failures** (§"The Derivation Chain", the
     Augustine/privation reading): Globalization, Instrumentalization, Flattening are
     each an *absence* of closure, not a positive feature; closure is exactly their
     joint absence; and the three are genuinely distinct.

  3. **Formal verification is phase-invariant** (§"Computation and Verification",
     §"central claim"): a proposition whose validity conditions `C` are independent
     of the generating phase is verified identically from every phase — generation is
     phase-indexed, `C` need not be.
-/

import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace PIE.PhaseIndex

/-! ## 1. Integrative depth as a partial order

The derivation chain has six nodes — the primitive (0) through S² (5). A perspective
is characterized by the set of chain-nodes whose structural content it can represent
without compression loss (§"Grounding the Depth Metric": "the deepest node in the
chain whose full structural content that perspective can represent"). Integrative
depth orders perspectives by inclusion of represented content. -/

/-- The six nodes of the derivation chain, primitive (0) → S² (5). -/
abbrev ChainNode := Fin 6

/-- A perspective: the set of chain-nodes it can represent without compression loss. -/
abbrev Perspective := Set ChainNode

/-- **Depth is a partial order** — reflexive, antisymmetric, transitive (inherited
    from set inclusion). -/
example : PartialOrder Perspective := inferInstance

/-- **Depth is genuinely partial, not total.** There are incomparable perspectives:
    two views integrating non-overlapping nodes, neither deeper than the other — the
    paper's "incommensurable" case. -/
theorem depth_not_total : ∃ p q : Perspective, ¬ p ≤ q ∧ ¬ q ≤ p := by
  refine ⟨{0}, {1}, ?_, ?_⟩
  · simp only [Set.le_eq_subset, Set.not_subset]
    exact ⟨0, rfl, by decide⟩
  · simp only [Set.le_eq_subset, Set.not_subset]
    exact ⟨1, rfl, by decide⟩

/-- The derivation chain as a *spine*: `spine k` is the perspective representing the
    first `k` nodes. (§"Grounding the Depth Metric": "a maximal totally ordered
    subset within the depth ordering — a spine that fixes the vertical scale".) -/
def spine (k : ℕ) : Perspective := {i | (i : ℕ) < k}

/-- Deeper along the chain ⇒ represents more: the spine is monotone. -/
theorem spine_mono {j k : ℕ} (h : j ≤ k) : spine j ≤ spine k :=
  fun _ hi => lt_of_lt_of_le hi h

/-- **The spine is totally ordered** — it is the vertical axis; perspectives branch
    horizontally at each level. -/
theorem spine_total (j k : ℕ) : spine j ≤ spine k ∨ spine k ≤ spine j :=
  (le_total j k).imp spine_mono spine_mono

/-! ## 2. The three failure modes as closure-failures

A consequence chain's structural signature: did it depart the origin state, is the
return-address to its generating conditions preserved, and does it return (close
back)? Closure is all three; each failure mode is a specific way closure fails. -/

/-- The structural signature of a consequence chain. -/
structure Consequence where
  /-- Did the chain leave the origin state (engage non-ordinary disclosure)? -/
  departs : Bool
  /-- Is the return-address to the generating conditions preserved? -/
  tracks  : Bool
  /-- Does the chain return — close back through ordinary functioning? -/
  returns : Bool

/-- **Closure**: the chain departs, keeps its return-address, and returns. -/
def Consequence.closes (c : Consequence) : Prop := c.departs ∧ c.tracks ∧ c.returns

/-- **Globalization** — failure of return: departs but never closes back (the
    consequence chain from state-truth to action never returns through ordinary
    functioning). -/
def Globalization (c : Consequence) : Prop := c.departs ∧ ¬ c.returns

/-- **Instrumentalization** — failure of tracking: the return-address from belief
    revision to its generating conditions is severed. -/
def Instrumentalization (c : Consequence) : Prop := ¬ c.tracks

/-- **Flattening** — refusal of departure: the chain from ordinary consciousness to
    non-ordinary disclosure is cut at the outset. -/
def Flattening (c : Consequence) : Prop := ¬ c.departs

/-- Globalization is an absence of closure (privation, not a positive feature). -/
theorem globalization_no_closure {c : Consequence} (h : Globalization c) :
    ¬ c.closes := by
  simp only [Globalization, Consequence.closes] at *; tauto

/-- Instrumentalization is an absence of closure. -/
theorem instrumentalization_no_closure {c : Consequence} (h : Instrumentalization c) :
    ¬ c.closes := by
  simp only [Instrumentalization, Consequence.closes] at *; tauto

/-- Flattening is an absence of closure. -/
theorem flattening_no_closure {c : Consequence} (h : Flattening c) :
    ¬ c.closes := by
  simp only [Flattening, Consequence.closes] at *; tauto

/-- **Closure is exactly the joint absence of the three failure modes.** Structural
    failure is missing closure; closure is the absence of all failure. -/
theorem closes_iff_no_failure (c : Consequence) :
    c.closes ↔ ¬ Globalization c ∧ ¬ Instrumentalization c ∧ ¬ Flattening c := by
  simp only [Consequence.closes, Globalization, Instrumentalization, Flattening]
  tauto

/-- **The three failure modes are genuinely distinct**: each is realizable without
    the other two. -/
theorem failure_modes_distinct :
    (∃ c, Globalization c ∧ ¬ Instrumentalization c ∧ ¬ Flattening c) ∧
    (∃ c, Instrumentalization c ∧ ¬ Globalization c ∧ ¬ Flattening c) ∧
    (∃ c, Flattening c ∧ ¬ Globalization c ∧ ¬ Instrumentalization c) := by
  refine ⟨⟨⟨true, true, false⟩, ?_⟩, ⟨⟨true, false, true⟩, ?_⟩, ⟨⟨false, true, true⟩, ?_⟩⟩ <;>
    simp [Globalization, Instrumentalization, Flattening]

/-! ## 3. Phase-invariance of formal verification

The paper's proposition schema is ⟨p, φ, d, C⟩ (§3.2). Here we carry content `p`,
generating phase `φ`, and validity conditions `C : Phase → Prop` (depth `d` lives in
§1). Phase-locked means `C` holds only in the generating phase; phase-invariant means
`C` is independent of phase. Formally-derived propositions are phase-invariant by
construction — their validity conditions are the proof's steps, checkable from any
phase. -/

/-- The proposition schema ⟨content, generating-phase, validity-conditions⟩. -/
structure PIProp (Content Phase : Type*) where
  /-- The propositional content `p`. -/
  content : Content
  /-- The generating phase `φ`. -/
  generatingPhase : Phase
  /-- The validity conditions `C`, as a predicate on phases. -/
  validity : Phase → Prop

variable {Content Phase : Type*}

/-- **Phase-locked**: valid only within the generating phase (`C = φ`). -/
def PIProp.PhaseLocked (q : PIProp Content Phase) : Prop :=
  ∀ ψ, q.validity ψ ↔ ψ = q.generatingPhase

/-- **Phase-invariant**: validity conditions independent of phase. -/
def PIProp.PhaseInvariant (q : PIProp Content Phase) : Prop :=
  ∀ ψ ψ', q.validity ψ ↔ q.validity ψ'

/-- **Phase-invariant verification is generating-phase-independent.** The verdict on
    a phase-invariant proposition is the same from every phase: generation may be
    phase-indexed, but `C` is not. This is the epistemic asymmetry the paper builds
    toward. -/
theorem PIProp.verdict_independent (q : PIProp Content Phase) (h : q.PhaseInvariant)
    (ψ ψ' : Phase) : q.validity ψ ↔ q.validity ψ' := h ψ ψ'

/-- **Phase-locked ≠ phase-invariant** (given a phase other than the generating one).
    A phase-locked proposition is not phase-invariant, so phase-invariance is a
    substantive property a proposition may or may not have — exactly what makes the
    schema epistemically productive when `C` and `φ` diverge. -/
theorem phaseLocked_not_phaseInvariant (q : PIProp Content Phase)
    (hlock : q.PhaseLocked) {ψ : Phase} (hψ : ψ ≠ q.generatingPhase) :
    ¬ q.PhaseInvariant := by
  intro hinv
  have h1 : q.validity q.generatingPhase := (hlock q.generatingPhase).mpr rfl
  have h2 : ¬ q.validity ψ := fun hv => hψ ((hlock ψ).mp hv)
  exact h2 ((hinv q.generatingPhase ψ).mp h1)

end PIE.PhaseIndex
