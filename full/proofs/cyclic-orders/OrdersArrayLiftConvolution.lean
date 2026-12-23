import OrdersArrayLiftWord

/-! Each split of the output exponent shares its degree
exactly between the input exponents. If either side exceeds
its own weight then that summand vanishes. -/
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


variable {P Q : PolyExpr d m}

lemma degree_split {a b t : Exponent m} (he : a+b=t) :
    degree a + degree b = degree t := by rw [← he,map_add]

lemma PolyWord.term (hp : PolyWord w k P) (hq : PolyWord w l Q)
    {a b t : Exponent m} (he : a+b=t) :
    Cyclic.Sharp.Balance.Word w (k+l-degree t) (fun x y => coeff a (P x y) * coeff b (Q x y)) := by
  by_cases ha : k < degree a
  · simp only [(hp a).1 ha,zero_mul]
    exact Cyclic.Sharp.Balance.Word.zero
  by_cases hb : l < degree b
  · simp only [(hq b).1 hb,mul_zero]
    exact Cyclic.Sharp.Balance.Word.zero
  exact ((hp a).2.mul (hq b).2).mono (by have := degree_split he; omega)

theorem PolyWord.mul (hp : PolyWord w k P) (hq : PolyWord w l Q) :
    PolyWord w (k+l) (fun x y => P x y * Q x y) := by
  intro t
  simp only [coeff_mul]
  constructor
  · intro ht x y
    refine sum_eq_zero fun a ha => ?_
    have hd := degree_split (mem_antidiagonal.mp ha)
    by_cases h : k < degree a.1
    · rw [(hp a.1).1 h,zero_mul]
    have hh : l < degree a.2 := by omega
    rw [(hq a.2).1 hh,mul_zero]
  exact Cyclic.Sharp.Balance.Word.sum (s:=antidiagonal t)
    (F:=fun a x y => coeff a.1 (P x y) * coeff a.2 (Q x y))
    fun a ha => hp.term hq (mem_antidiagonal.mp ha)

#print axioms degree_split
#print axioms PolyWord.term
#print axioms PolyWord.mul

end Cyclic.Orders.Joint.ArrayLift
end
