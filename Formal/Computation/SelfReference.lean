/-
  Self-reference with return, and the Type-0 threshold.

  Paper, §"The Minimal Geometric Carrier":

    "Any formal system adequate to represent this chain must handle self-reference
     with return. In the Chomsky hierarchy, that capacity first appears at Type 0:
     below it (Types 1, 2, 3), self-reference with return is not a structural
     property of the system."

  Two genuinely-provable facts pin this down, both at the universal-computation
  (Type 0 / partial-recursive `Code`) threshold:

  1. **Self-reference with return is a theorem there** — Kleene's recursion theorem
     (`Closure.closure_is_a_theorem` / `self_reference_with_return`).

  2. **Type 0 strictly exceeds the lower classes** — the halting set is recognizable
     at Type 0 (recursively enumerable) but is *not decidable*. Every language in
     Types 3–1 (regular, context-free, context-sensitive) is decidable, so the
     halting set is recognized at the universal-computation threshold and at no
     level below it. (We prove the r.e.-but-undecidable separation outright; that
     the lower classes are decidable is the standard classical fact, not re-derived
     here.)

  What is deliberately NOT done: we do not dress an enumeration `{Type3,…,Type0}`
  with hand-assigned "capacity" numbers and call the arithmetic a hierarchy
  theorem. The separation below is the real computability-theoretic one.
-/

import Mathlib.Computability.Halting
import Mathlib.Computability.PartrecCode
import Formal.Computation.Closure

namespace PIE.Computation

open Nat.Partrec Nat.Partrec.Code

/-- The halting set at input `n`: the codes (programs) that halt on `n`. This is the
    canonical recursively-enumerable (Type-0) language. -/
def haltingSet (n : ℕ) : Code → Prop := fun c => (Code.eval c n).Dom

/-- **The halting set is Type-0 recognizable** (recursively enumerable): there is a
    universal procedure that accepts exactly the halting programs. -/
theorem haltingSet_re (n : ℕ) : REPred (haltingSet n) :=
  ComputablePred.halting_problem_re n

/-- **The halting set is not decidable.** No total procedure decides halting. -/
theorem haltingSet_not_computable (n : ℕ) : ¬ ComputablePred (haltingSet n) :=
  ComputablePred.halting_problem n

/-- **Type 0 strictly exceeds the decidable classes.** The halting set is
    recognizable at the universal-computation threshold (r.e.) yet not decidable.
    Since every regular, context-free, and context-sensitive language is decidable,
    this language is recognized at Type 0 and at no level below it — the same
    threshold at which self-reference with return (Kleene's recursion theorem) is a
    theorem. This is the formal content of "the capacity first appears at Type 0." -/
theorem type0_strictly_exceeds_decidable (n : ℕ) :
    REPred (haltingSet n) ∧ ¬ ComputablePred (haltingSet n) :=
  ⟨haltingSet_re n, haltingSet_not_computable n⟩

/-- Self-reference with return is a theorem at this same threshold (Kleene's
    recursion theorem), re-exported here to co-locate it with the separation: the
    universal-computation level both *closes* (every total computable `f` has a
    fixed code) and *exceeds* the decidable classes (undecidable r.e. sets exist). -/
theorem self_reference_at_threshold {f : Code → Code} (hf : Computable f) :
    ∃ c : Code, Code.eval (f c) = Code.eval c :=
  closure_is_a_theorem hf

end PIE.Computation
