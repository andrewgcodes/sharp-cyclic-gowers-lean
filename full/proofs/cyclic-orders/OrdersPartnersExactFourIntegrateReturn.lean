import OrdersPartnersExactFourIntegrateCompare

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

open Skew (left)

lemma eight_loss (hL : 2 ≤ L) : eps (2*L) + 8*eps (10*L) ≤ eps L := by
  have h₁ := eps_antitone (by omega : L+1 ≤ 2*L)
  have h₂ : 8*eps (10*L) ≤ eps (L+1) := by
    rw [show (8:ℝ) = 2^3 by norm_num]
    exact (mul_le_mul_of_nonneg_left (eps_antitone (by omega : 3+(L+1) ≤ 10*L))
      (by norm_num : (0:ℝ) ≤ 2^3)).trans_eq (shift_bits 3 _)
  have hh := shift_bits 1 L
  rw [add_comm 1 L,pow_one] at hh
  linarith only [h₁,h₂,hh]

variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ} {w : ZMod p → ℝ}

lemma double_bohr (hL : 2 ≤ L) {z : ZMod p} (hz : Bohr U (eps (40*L)) z) :
    Bohr U (eps L) (2*z) := by
  intro i
  have h₁ : |center (U i*z)+center (U i*z)| ≤ eps L := by
    apply (abs_add_le _ _).trans
    have h₂ := (hz i).trans (eps_antitone (by omega : L+1 ≤ 40*L))
    have hh := shift_bits 1 L
    rw [add_comm 1 L,pow_one] at hh
    linarith
  have hsmall : eps L < 1/2 :=
    (eps_antitone hL).trans_lt (by norm_num [eps])
  rwa [two_mul,mul_add,center_add (h₁.trans_lt hsmall)]

lemma doubled_test (hL : 2 ≤ L) (hp : (2:ZMod p) ≠ 0)
    (h : SymmetricData L f U A b) (hw : Kernel U (40*L) M w) :
    ∃ α : ZMod p, eps L ≤ 𝔼 z, w z * ‖hat (delta (2*z) f) (left A b (2*z)+α)‖^2 := by
  let σ := Equiv.mulLeft₀ 2 hp
  let v := fun z => w (σ.symm z)
  have hmean : (𝔼 z, v z) = 1 := (Fintype.expect_equiv σ.symm v w (fun _ => rfl)).trans hw.mean
  have hfourier (ξ : ZMod p) : ∃ c : ℝ, 0 ≤ c ∧ (𝔼 z, (v z:ℂ) * chi ξ z) = c := by
    obtain ⟨c,hc,he⟩ := hw.fourier (2*ξ)
    refine ⟨c,hc,Eq.trans ?_ he⟩
    symm
    refine Fintype.expect_equiv σ _ _ (fun z => ?_)
    rw [show v (σ z) = w z by simp [v]]
    change _ = (w z:ℂ) * chi ξ (2*z)
    rw [chi,chi,show 2*ξ*z = ξ*(2*z) by ring]
  have hleak : (𝔼 z, if Bohr U (eps L) z then 0 else v z) ≤ eps L := by
    have h₁ : (𝔼 z, if Bohr U (eps L) z then 0 else v z) =
              𝔼 z, if Bohr U (eps L) (2*z) then 0 else w z := by
      symm
      apply Fintype.expect_equiv σ
      intro z
      rw [show v (σ z) = w z by simp [v]]
      rfl
    rw [h₁]
    apply le_trans _ (hw.leakage.trans (eps_antitone (by omega)))
    apply expect_le_expect
    intro z _
    by_cases hz : Bohr U (eps (40*L)) z
    · rw [if_pos hz,if_pos (double_bohr hL hz)]
    rw [if_neg hz]
    split
    · exact (hw.pos _).le
    exact le_rfl
  obtain ⟨α,hα⟩ := h.test v (fun z => (hw.pos _).le) hmean hfourier hleak
  refine ⟨α,hα.trans_eq ?_⟩
  symm
  refine Fintype.expect_equiv σ _ _ (fun z => ?_)
  rw [show v (σ z) = w z by simp [v]]
  rfl

theorem twisted_mass (hL : 2 ≤ L) (hd : d ≤ 2^(10*L)) (hr : r+1 ≤ 2^(3*L))
    (hp : 2^(40*L) ≤ p) (hp₂ : (2:ZMod p) ≠ 0)
    (hf : Bdd f) (h : SymmetricData L f U A b) (hw : Kernel U (40*L) M w) :
    ∃ α, eps (2*L) ≤ 𝔼 z, w z * ‖hat (delta z (twist A b f)) α‖^2 := by
  obtain ⟨α,hα⟩ := doubled_test hL hp₂ h hw
  refine ⟨2*α,?_⟩
  let X := fun z => ‖hat (delta (2*z) f) (left A b (2*z)+α)‖^2
  let Y := fun z => ‖hat (delta z (twist A b f)) (2*α)‖^2
  have hs : 0 ≤ eps (10*L) := by unfold eps; positivity
  have hv : (𝔼 z, w z * X z) ≤
      𝔼 z, (w z * Y z + w z * (6*eps (10*L)) + if Bohr U (eps (40*L)) z then 0 else w z) := by
    apply expect_le_expect
    intro z _
    have hwz := (hw.pos z).le
    split
    next hz =>
      rw [add_zero,← mul_add]
      exact mul_le_mul_of_nonneg_left (compare hL hd hr hp hp₂ hf h z hz α) hwz
    refine (mul_le_of_le_one_right hwz ?_).trans (le_add_of_nonneg_left ?_)
    · exact pow_le_one₀ (norm_nonneg _) (hat_bdd (delta_unit hf _) _)
    unfold Y
    positivity
  rw [expect_add_distrib,expect_add_distrib,← expect_mul,hw.mean,one_mul] at hv
  change eps L ≤ 𝔼 z, w z * X z at hα
  change eps (2*L) ≤ 𝔼 z, w z * Y z
  linarith only [hα,hv,hw.leakage,eight_loss hL,eps_antitone (by omega : 10*L ≤ 40*L),hs]

#print axioms twisted_mass

end Cyclic.Orders.NearFour.Exact.Integration
end
