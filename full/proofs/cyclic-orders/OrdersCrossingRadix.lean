import OrdersCrossingArrayOrbit

/-! Split a signed coefficient by its absolute value.
The quotient bound is inclusive, so the two extreme
endpoints are retained at every stage. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
open NearFour.Exact (InBox)
open Cyclic.Orders.Flag (box_neg box_sub box_mono)
variable {p r e L H T N : ℕ} {U : Fin e → ZMod p}
variable {x y a b z : ZMod p}
variable {n k : ℕ}


lemma split_abs {R Q : ℕ} (hr : 0 < R) {c : ℤ} (hc : c.natAbs ≤ R*Q) :
    ∃ u v : ℤ, u.natAbs ≤ Q ∧ v.natAbs ≤ R ∧ c = u*(R:ℤ)+v := by
  have hq : c.natAbs / R ≤ Q :=
    (Nat.div_le_div_right hc).trans_eq (Nat.mul_div_cancel_left Q hr)
  have hv := (Nat.mod_lt c.natAbs hr).le
  have he : (c.natAbs:ℤ) =
      ((c.natAbs / R:ℕ):ℤ) * (R:ℤ) + ((c.natAbs % R:ℕ):ℤ) := by
    have hm := Nat.mod_add_div c.natAbs R
    rw [add_comm,Nat.mul_comm R] at hm
    exact_mod_cast hm.symm
  by_cases hs : 0 ≤ c
  · exact ⟨(c.natAbs/R:ℕ),(c.natAbs%R:ℕ),hq,hv,by omega⟩
  refine ⟨-((c.natAbs/R:ℕ):ℤ),-((c.natAbs%R:ℕ):ℤ),?_,?_,?_⟩
  · rw [Int.natAbs_neg]
    exact hq
  · rw [Int.natAbs_neg]
    exact hv
  rw [neg_mul]
  omega

lemma split_digit {c : ℤ} (hc : c.natAbs ≤ 2^(n*(k+1))) :
    ∃ u v : ℤ, u.natAbs ≤ 2^(n*k) ∧ v.natAbs ≤ 2^n ∧ c = u*(2:ℤ)^n+v := by
  rw [Nat.mul_succ,pow_add,mul_comm] at hc
  obtain ⟨u,v,hu,hv,he⟩ := split_abs (by positivity) hc
  exact ⟨u,v,hu,hv,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using he⟩

#print axioms split_abs
#print axioms split_digit

end Cyclic.Orders.Joint.Crossing
end
