import OrdersPartnersExactFourIntegratePhase
import OrdersControlExactFourCenter

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Integration
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (eps)
open ProductKernel (eps_antitone shift_bits)
open Control.Period (phase_norm)
variable {p d r L M n a : ℕ}
variable {U : Fin d → ZMod p} {A : Fin r → ZMod p} {b : Fin r → ℤ}

section
variable [NeZero p] {f : ZMod p → ℂ}
open Skew (left)

lemma hat_bdd (hf : Bdd f) (α : ZMod p) : ‖hat f α‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro y _
  rw [norm_mul,Complex.norm_conj,norm_chi,mul_one]
  exact hf _

lemma err_bit (hL : 2 ≤ L) (hr : r+1 ≤ 2^(3*L)) :
    16*(r+1:ℝ)*eps (40*L) ≤ eps (10*L) := by
  have hb : 16*(r+1:ℝ) ≤ 2^(30*L) := by
    have hh : 16*(r+1) ≤ 2^(30*L) := (Nat.mul_le_mul_left 16 hr).trans (by
      rw [show 16 = (2:ℕ)^4 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast hh
  apply (mul_le_mul_of_nonneg_right hb (by unfold eps;positivity : 0 ≤ eps (40*L))).trans
  rw [show 40*L = 30*L + 10*L by omega,shift_bits]

lemma phase_error (hL : 2 ≤ L) (hr : r+1 ≤ 2^(3*L)) (hf : Bdd f)
    (h : SymmetricData L f U A b) (z : ZMod p) (hz : Bohr U (eps (40*L)) z)
    (α y : ZMod p) (hy : ∀ i, center (U i*(y+z)) = center (U i*y)+center (U i*z)) :
    ‖delta (2*z) f (2*y) * conj (chi (left A b (2*z)+α) (2*y)) -
       e (2*Q A b z) * (delta z (twist A b f) y * conj (chi (2*α) y))‖ ≤ eps (10*L) := by
  have hs := h.symmetry z (hz.mono (eps_antitone (by omega)))
  have hc : eps (40*L) ≤ 1/8 :=
    (eps_antitone (by omega : 3 ≤ 40*L)).trans (by norm_num [eps])
  rw [derivative h.toContains hz hc hs α y hy,← mul_one_sub, norm_mul,
      norm_mul,Complex.norm_conj,norm_chi,mul_one]
  apply (mul_le_of_le_one_left (norm_nonneg _) (delta_unit hf _ _)).trans
  rw [norm_sub_rev]
  refine (Control.Period.phase_step _).trans ?_
  rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he := error_le h.toContains hz y
  linarith only [he,err_bit hL hr]

end
open Skew (left)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
theorem compare (hL : 2 ≤ L) (hd : d ≤ 2^(10*L)) (hr : r+1 ≤ 2^(3*L))
    (hp : 2^(40*L) ≤ p) (hp₂ : (2:ZMod p) ≠ 0)
    (hf : Bdd f) (h : SymmetricData L f U A b)
    (z : ZMod p) (hz : Bohr U (eps (40*L)) z) (α : ZMod p) :
    ‖hat (delta (2*z) f) (left A b (2*z)+α)‖^2 ≤
      ‖hat (delta z (twist A b f)) (2*α)‖^2 + 6*eps (10*L) := by
  let v := fun y : ZMod p => delta (2*z) f (2*y) * conj (chi (left A b (2*z)+α) (2*y))
  let w := fun y => e (2*Q A b z) * (delta z (twist A b f) y * conj (chi (2*α) y))
  let X := hat (delta (2*z) f) (left A b (2*z)+α)
  let Y := hat (delta z (twist A b f)) (2*α)
  have he : X = 𝔼 y, v y := by
    symm
    exact Fintype.expect_equiv (Equiv.mulLeft₀ 2 hp₂) _ _ (fun _ => rfl)
  have he' : (𝔼 y, w y) = e (2*Q A b z) * Y := by unfold w Y hat; rw [mul_expect]
  obtain ⟨_,E,_,hE,_,hwrap⟩ := CenterGuard.common (by omega : 2 ≤ 10*L) hd
    (by rw [show 4*(10*L) = 40*L by omega]; exact hp) U
  have hh : ‖X - e (2*Q A b z) * Y‖ ≤ 3*eps (10*L) := by
    rw [he,← he',← expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    have e0 : 0 ≤ eps (10*L) := by unfold eps; positivity
    calc
      _ ≤ 𝔼 y, (eps (10*L) + 2 * (if E y then (1:ℝ) else 0)) := by
        apply expect_le_expect
        intro y _
        by_cases hy : E y
        · rw [if_pos hy]
          apply (norm_sub_le _ _).trans
          simp only [v,w,norm_mul,Complex.norm_conj,norm_chi,phase_norm,mul_one,one_mul]
          have hw := delta_unit (twist_bdd (A := A) (b := b) hf) z y
          linarith only [e0,hw,delta_unit hf (2*z) (2*y)]
        rw [if_neg hy,mul_zero,add_zero]
        exact phase_error hL hr hf h z hz α y
          (hwrap y hy z (by rwa [show 4*(10*L) = 40*L by omega]))
      _ ≤ _ := by
        rw [expect_add_distrib,expect_const univ_nonempty,← mul_expect,← Gowers.pr_expect]
        linarith
  have hg := norm_sub_norm_le X (e (2*Q A b z)*Y)
  rw [norm_mul,phase_norm,one_mul] at hg
  have hx : ‖X‖ ≤ 1 := hat_bdd (delta_unit hf _) _
  have hy : ‖Y‖ ≤ 1 := hat_bdd (delta_unit (twist_bdd hf) _) _
  change ‖X‖^2 ≤ ‖Y‖^2 + 6*eps (10*L)
  have hxy := mul_le_mul_of_nonneg_right (hg.trans hh) (add_nonneg (norm_nonneg X) (norm_nonneg Y))
  have hc := mul_le_mul_of_nonneg_left (add_le_add hx hy)
    (show 0 ≤ 3*eps (10*L) by unfold eps; positivity)
  nlinarith only [hxy,hc]

#print axioms compare

end Cyclic.Orders.NearFour.Exact.Integration
end
