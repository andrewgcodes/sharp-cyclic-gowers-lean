import OrdersArrayLiftLookup
import SharpControlWords

/-! Charge the sample degree before counting the
weighted degree in the two coefficient vectors. Terms
that exceed the budget have zero coefficient. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {l : ℕ}


abbrev PolyExpr (d m : ℕ) := Vec d → Vec d → MvPolynomial (Fin m) ℝ

def PolyWord (w : Fin d → ℕ) (k : ℕ) (P : PolyExpr d m) : Prop :=
  ∀ t : Exponent m,
    (k < degree t → ∀ x y, coeff t (P x y) = 0) ∧
    Cyclic.Sharp.Balance.Word w (k-degree t) (fun x y => coeff t (P x y))

variable {P Q : PolyExpr d m}

lemma PolyWord.zero : PolyWord w k (fun _ _ => (0 : MvPolynomial (Fin m) ℝ)) := by
  intro t
  refine ⟨fun _ _ _ => coeff_zero _,?_⟩
  simp only [coeff_zero]
  exact Cyclic.Sharp.Balance.Word.zero

lemma PolyWord.add (h : PolyWord w k P) (h' : PolyWord w k Q) :
    PolyWord w k (fun x y => P x y + Q x y) := by
  intro t
  simp only [coeff_add]
  refine ⟨?_,(h t).2.add (h' t).2⟩
  intro ht x y
  rw [(h t).1 ht,(h' t).1 ht,add_zero]

lemma PolyWord.mono (h : PolyWord w k P) (hle : k ≤ l) : PolyWord w l P :=
  fun t => ⟨fun ht => (h t).1 (hle.trans_lt ht),(h t).2.mono (Nat.sub_le_sub_right hle _)⟩

lemma PolyWord.scale (q : ℚ) (h : PolyWord w k P) :
    PolyWord w k (fun x y => C (q:ℝ) * P x y) := by
  intro t
  simp only [coeff_C_mul]
  refine ⟨?_,(h t).2.scale q⟩
  intro ht x y
  rw [(h t).1 ht,mul_zero]

#print axioms PolyWord.zero
#print axioms PolyWord.add
#print axioms PolyWord.mono
#print axioms PolyWord.scale

end Cyclic.Orders.Joint.ArrayLift
end
