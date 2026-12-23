import OrdersPolarWord

/-! Quantify the signed outer words without
any factor depending on the size of a generator or on
the prime. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
open NearFour.Exact.Test (turn_of_cast)
variable {k : ℕ} {i : Fin m} {B : ℝ}
variable (a : X p r) (b : Fin (copiesDiag r) → ZMod p) (c : ZMod p)
    (h : X p r) (z : X p r → Fin k → ℤ)


lemma signed_abs {M : ℤ} (u : X p r → ℤ) (hu : ∀ x, |u x| ≤ M) :
    |signedSum a b c h u| ≤ (copiesDiag r:ℤ)*((2:ℤ)^r*M) := by
  unfold signedSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hv (j : Fin (copiesDiag r)) :
      |∑ w : Word r, (-1:ℤ)^w.card * u (node a b c h j w)| ≤
        ∑ _w : Word r, M := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun w _ => ?_
    simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using
      hu (node a b c h j w)
  refine (sum_le_sum (s:=univ) (fun j _ => hv j)).trans_eq ?_
  simp [Word]

lemma word_side {n : ℕ} (hz : ∀ x j, (z x j).natAbs ≤ 2^n) (j : Fin k) :
    (wordAt a b c h z j).natAbs ≤ copiesDiag r*(2^r*2^n) := by
  have hh : |wordAt a b c h z j| ≤ (copiesDiag r:ℤ)*(2^r*2^n) := by
    apply signed_abs
    intro x
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hz x j
  rw [Int.abs_eq_natAbs] at hh
  exact_mod_cast hh

lemma price_three {n : ℕ} (a : X p 3) (b : Fin (copiesDiag 3) → ZMod p)
    (c : ZMod p) (h : X p 3) (z : X p 3 → Fin k → ℤ)
    (hz : ∀ x j, (z x j).natAbs ≤ 2^n) (j : Fin k) :
    (wordAt a b c h z j).natAbs ≤ 2^(n+9) := by
  refine (word_side a b c h z hz j).trans ?_
  rw [← mul_assoc,pow_add,mul_comm (2^n)]
  exact Nat.mul_le_mul_right _ (by decide)

#print axioms signed_abs
#print axioms word_side
#print axioms price_three

end Cyclic.Orders.Joint.Polarize
end
