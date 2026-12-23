import OrdersPartnersExactFourIntegrateSmooth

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

lemma signal_form (h : Skew.Contains U A b) (κ : ZMod p) :
    ∃ T : Vec (d+1) →ₗ[ℝ] Vec (d+1) →ₗ[ℝ] ℝ, ∀ x : ZMod p,
      T (CenterGuard.tuple (stack κ U) x) (CenterGuard.tuple (stack κ U) x) = 2 * Q A b x := by
  obtain ⟨i,hi⟩ := h.one
  choose j hj using h.freqs
  let L : Vec (d+1) →ₗ[ℝ] ℝ := 2 • LinearMap.proj i.succ
  let R : Vec (d+1) →ₗ[ℝ] ℝ := ∑ l : Fin r, (b l : ℝ) • LinearMap.proj (j l).succ
  refine ⟨L.smulRight R,fun x => ?_⟩
  simp only [L,R,LinearMap.smulRight_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    LinearMap.sum_apply,LinearMap.add_apply,smul_eq_mul,two_smul,CenterGuard.tuple,stack,Fin.cons_succ,hi,hj,one_mul,Q]
  ring

lemma guard_cost (F g : ZMod p → ℂ) [NeZero p] (hF : Bdd F) :
    (𝔼 x, F x).re ≤ ‖𝔼 x, g x * F x‖ + 𝔼 x, ‖g x-1‖ := by
  have h : ‖(𝔼 x, g x * F x) - (𝔼 x, F x)‖ ≤ 𝔼 x, ‖g x-1‖ := by
    rw [← expect_sub_distrib]
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
    intro i _
    rw [← sub_one_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hF i)
  refine (Complex.re_le_norm _).trans ?_
  have ht := norm_sub_norm_le (𝔼 x, F x) (𝔼 x, g x * F x)
  rw [norm_sub_rev] at ht
  linarith

lemma return_bits (hL : 2 ≤ L) :
    eps (5*L) + eps (10*L) ≤ eps (2*L)^2/2 := by
  have he : 2 * eps (4*L+2) = eps (2*L)^2/2 := by
    unfold eps
    rw [show 4*L+2 = 2*L*2+2 by omega,pow_add,pow_mul]
    ring
  rw [← he,two_mul]
  exact add_le_add (eps_antitone (by omega)) (eps_antitone (by omega))

lemma stable_bits (hL : 2 ≤ L) :
    (2:ℝ)^(4*(10*L))+2*2^(25*(25*(40*L)))+8 ≤ 2^(25004*L) := by
  have h₁ : (2:ℝ)^(4*(10*L)) ≤ 2^(25000*L) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : (8:ℝ) ≤ 2^(25000*L) :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₃ : (2:ℝ)^(25000*L+2) ≤ 2^(25004*L) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at h₃
  rw [show 25*(25*(40*L)) = 25000*L by omega]
  linarith

variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}

theorem signal (hL : 2 ≤ L) (hd : d+1 ≤ 2^(10*L)) (hr : r+1 ≤ 2^(3*L))
    (hp : 2^(40*L) ≤ p) (hp₂ : (2:ZMod p) ≠ 0)
    (hf : Bdd f) (h : SymmetricData L f U A b) :
    ∃ (V : Fin (d+1) → ZMod p) (w : ZMod p → ℂ)
      (T : Vec (d+1) →ₗ[ℝ] Vec (d+1) →ₗ[ℝ] ℝ),
      Stable ((2:ℝ)^(25004*L)) (CenterGuard.tuple V) w ∧
      eps (5*L) ≤ ‖𝔼 y, f (2*y) *
        (w y * e (T (CenterGuard.tuple V y) (CenterGuard.tuple V y)))‖ := by
  have hd' : d ≤ 2^(10*L) := by omega
  have hu : d ≤ 2^(40*L) := hd'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hw := ProductKernel.good_kernel (by omega : 2 ≤ 40*L) hu U
  have hv := ProductKernel.good_kernel (by omega : 2 ≤ 25*(40*L))
    (hu.trans (Nat.pow_le_pow_right (by decide) (by omega : 40*L ≤ 25*(40*L)))) U
  let v := ProductKernel.kernel U (25*(40*L))
  obtain ⟨α,hα⟩ := twisted_mass hL hd' hr hp hp₂ hf h hw
  obtain ⟨κ,hκ⟩ := mass_return (twist_bdd hf) hw hv α (by unfold eps; positivity) hα
  let V := stack κ U
  obtain ⟨g,E,hg,hE,hg',_⟩ := CenterGuard.common (by omega : 2 ≤ 10*L) hd
    (by rw [show 4*(10*L) = 40*L by omega]; exact hp) V
  have hcost : (𝔼 x, ‖g x-1‖) ≤ eps (10*L) := by
    rw [pr_expect] at hE
    exact (expect_le_expect (fun x _ => hg' x)).trans hE
  let F := modulate κ (twist A b f)
  let R := blur v F
  have hF : Bdd F := modulate_bdd _ (twist_bdd hf)
  have hR : Bdd R := blur_bdd hv hF
  obtain ⟨T,hT⟩ := signal_form h.toContains κ
  let w := fun x => g x * modulate κ R x
  refine ⟨V,w,T,(stable_weight hv hF κ hg).mono (stable_bits hL),?_⟩
  have he (x : ZMod p) :
      f (2*x) * (w x * e (T (CenterGuard.tuple V x) (CenterGuard.tuple V x))) =
      g x * (F x * R x) := by
    rw [show T _ _ = _ from hT x]
    dsimp only [w,F,modulate,twist]
    ring
  simp only [he]
  have hh := guard_cost (fun x => F x * R x) g
    (fun x => by rw [norm_mul];exact mul_le_one₀ (hF x) (norm_nonneg _) (hR x))
  change eps (2*L)^2/2 ≤ (𝔼 x, F x * R x).re at hκ
  linarith only [hκ,hh,hcost,return_bits hL]

#print axioms signal

end Cyclic.Orders.NearFour.Exact.Integration
end
