/-
  Closure at the universal-computation threshold.

  Paper, §"The Minimal Geometric Carrier":

    "At this threshold, Kleene's recursion theorem establishes that for any total
     computable function f there exists a program e such that φ_e = φ_{f(e)} —
     self-reference with return is a *theorem*, not an additional assumption. ...
     Universal computation does not merely generate; it closes."

  This is proven outright, with zero custom axioms, by Mathlib's recursion theorem
  for the partial-recursive codes (`Nat.Partrec.Code.fixed_point`). The codes are
  the canonical universal model (Type 0 in the Chomsky hierarchy); the fixed-point
  theorem is the formal content of "self-reference with return."
-/

import Mathlib.Computability.PartrecCode

namespace PIE.Computation

open Nat.Partrec

/-- **Kleene's recursion theorem** (Rogers' fixed-point form), restated for the
    derivation. For any total computable `f : Code → Code` there is a code `c`
    whose denotation is fixed: `c` and `f c` compute the same partial function.

    This is the paper's "self-reference with return is a theorem": the closure
    present in the primitive — recognition returning to itself — is a *provable*
    property of any system at the universal-computation threshold. -/
theorem closure_is_a_theorem {f : Code → Code} (hf : Computable f) :
    ∃ c : Code, Code.eval (f c) = Code.eval c :=
  Code.fixed_point hf

/-- **Kleene's second recursion theorem.** For any partial recursive
    `f : Code → ℕ →. ℕ` there is a code `c` with `Code.eval c = f c`: a program
    with access to its own index. The stronger "self-reference with return." -/
theorem self_reference_with_return {f : Code → ℕ →. ℕ} (hf : Partrec₂ f) :
    ∃ c : Code, Code.eval c = f c :=
  Code.fixed_point₂ hf

/-- The closure is genuinely a return, not mere existence: the witnessing code `c`
    is a *fixed point* of the denotation semantics under `f`. Recorded as the exact
    equational form the paper invokes (`φ_e = φ_{f(e)}`). -/
theorem closure_fixed_point {f : Code → Code} (hf : Computable f) :
    ∃ c : Code, Code.eval c = Code.eval (f c) :=
  (closure_is_a_theorem hf).imp fun _ h => h.symm

end PIE.Computation
