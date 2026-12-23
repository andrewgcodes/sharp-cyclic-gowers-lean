import OrdersMomentsExactFourTranspose

/-! Compare the Weyl character first on the two short sample endpoints,
then on a short reciprocal argument. Keeping the exact difference of
the skews avoids putting the endpoint difference back into a Bohr set. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open Gowers
open scoped ComplexConjugate
namespace Skew
variable {p r d : ℕ} [NeZero p] {U : Fin d → ZMod p}
  {A : Fin r → ZMod p} {b : Fin r → ℤ} {δ : ℝ}

lemma flip (x y : ZMod p) : chi x y = chi y x := by rw [chi,chi,mul_comm]

lemma sub_left (x y z : ZMod p) : chi (x-y) z = chi x z * conj (chi y z) := by
  rw [flip,chi_sub,flip z x,flip z y]

def comm (A : Fin r → ZMod p) (b : Fin r → ℤ) (t s z : ZMod p) :=
  chi (left A b t - left A b s) z * conj (chi (t-s) (left A b z))

lemma comm_norm (A : Fin r → ZMod p) (b : Fin r → ℤ) (t s z : ZMod p) :
    ‖comm A b t s z‖ = 1 := by simp [comm]

lemma comm_estimate (h : Contains U A b) {t s z : ZMod p}
    (ht : Bohr U δ z ∨ Bohr U δ t) (hs : Bohr U δ z ∨ Bohr U δ s) :
    ‖comm A b t s z - chi (skew A b t - skew A b s) z‖ ≤ 16*((r+1:ℝ)*δ) := by
  have he : skew A b t - skew A b s =
      left A b t - left A b s - (right A b t - right A b s) := by unfold skew; abel
  rw [comm,he,sub_left (_ - _) (_ - _),flip (t-s),← mul_sub,norm_mul,norm_chi,one_mul,
    ← map_sub,Complex.norm_conj]
  exact shift h ht hs

lemma comm_reverse (h : Contains U A b) {t s z : ZMod p} (hz : Bohr U δ z) :
    ‖comm A b t s z - conj (chi (skew A b z) (t-s))‖ ≤ 16*((r+1:ℝ)*δ) := by
  rw [comm,flip (t-s),skew,sub_left (left A b z) (right A b z),map_mul,show ∀ y : ℂ, conj (conj y) = y from fun y => by simp,mul_comm _ (chi _ _),
    ← sub_mul,norm_mul,Complex.norm_conj,norm_chi,mul_one,sub_left,chi_sub]
  refine (unit_product (norm_chi _ _) (norm_chi _ _)).trans ?_
  have h₁ := swap (t := t) h (Or.inr hz)
  have h₂ := swap (t := s) h (Or.inr hz)
  linarith only [h₁,h₂]

lemma reciprocal (h : Contains U A b) {t s z : ZMod p} (hz : Bohr U δ z) :
    ‖chi (skew A b z) (t-s) - 1‖ ≤
      32*((r+1:ℝ)*δ) + ‖chi (skew A b t - skew A b s) z - 1‖ := by
  have hx := comm_estimate (t := t) (s := s) h (Or.inl hz) (Or.inl hz)
  have hy := comm_reverse (t := t) (s := s) h hz
  have hw := norm_sub_le_norm_sub_add_norm_sub (comm A b t s z)
    (chi (skew A b t - skew A b s) z) 1
  have hu := norm_sub_le_norm_sub_add_norm_sub
    (conj (chi (skew A b z) (t-s))) (comm A b t s z) 1
  rw [norm_sub_rev (conj _) (comm _ _ _ _ _),
    show conj (chi (skew A b z) (t-s)) - 1 = conj (chi (skew A b z) (t-s)-1) by simp,
    Complex.norm_conj] at hu
  linarith only [hx,hy,hw,hu]

end Skew
#print axioms Skew.reciprocal
end Cyclic.Orders.NearFour.Exact
end
