import OrdersBracketForwardTransfer
import OrdersApexCarry

/-! Uniform rates for producing the degree-(k-1) summand on the
fixed cover, with a linear exceptional loss independent of the
input complexity, the prime, and the sizes of the alphabets. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube
open scoped Classical
set_option autoImplicit false
variable {k j a b L M d r : ℕ} {η : ℝ} {H K : Type} [AddCommGroup H] [AddCommGroup K]

namespace ForwardII

def AfterReduction (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {η : ℝ}, 0 ≤ η → C*η ≤ 1 → ∀ g : Domain p a b → ℝ,
      ReducedExpansion k j L η g → ∀ h : a ≤ a*(k-1),
      ∃ Z : Domain p (a*(k-1)) b → ℝ, NP (k-1) (L^C) Z ∧
        VertexExpansion k (j-1) (L^C) (C*η) (fun x => g (project p b h x) - Z x)

def Reduction (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    R ≤ p → ∀ {η : ℝ}, Sharp.eps L ≤ η → C*η ≤ 1 → ∀ g : Domain p a b → ℝ,
      MixedExpansion k j L η g → ReducedExpansion k j (L^C) (C*η) g

theorem after_reduction (hj : j ≤ k) (hc : Carry k j a b) :
    AfterReduction k j a b := by
  obtain ⟨u,hu,carryAt⟩ := hc
  obtain ⟨D,hD⟩ := exists_nat_gt
    (max (1 / Moments.radius k) (1 + Moments.volume k * Moments.commonCost k))
  let C := D + widen k * u * 5
  have hD' : (D : ℝ) ≤ C := by exact_mod_cast Nat.le_add_right D (widen k*u*5)
  have hC : 1 ≤ C := by unfold C widen; exact Nat.succ_le_of_lt (by positivity)
  refine ⟨C,hC,?_⟩
  intro L hL
  let M := L^widen k
  let N := M^u
  have hM : L ≤ M := Nat.le_self_pow (by unfold widen; omega) L
  have hMN : M ≤ N := Nat.le_self_pow (by omega) M
  have hBudget : N^5 ≤ L^C := by
    unfold N M
    rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  obtain ⟨P,hP⟩ := carryAt M (hL.trans hM)
  refine ⟨P,?_⟩
  intro p _ hp η hη hsmall g hg h
  have hs : η ≤ Moments.radius k := by
    have h₁ : 1 / Moments.radius k ≤ C := (le_max_left _ _).trans (hD.le.trans hD')
    have h₂ := (mul_le_mul_of_nonneg_right h₁ hη).trans hsmall
    rwa [one_div,inv_mul_le_iff₀ (Moments.radius_pos k),mul_one] at h₂
  obtain ⟨d,hd,F,hF,z,hz,hl,S,hS,hf,he⟩ := hg
  obtain ⟨v,hv,hs'⟩ := recover_star hj hL hη (tolerance hη hs) hz hl
  let ρ := project p b h
  obtain ⟨Z,hZ,r,hr,B,hB,hw⟩ := hP hp ρ (project_cast h) (hd.trans hM) F v
    (fun i => (hF i).mono hM) hv
  have ht := transfer (Z := Z) ρ (project_onto p b h) hL (hM.trans hMN)
    hS hf he hs' hr hB (fun x c hxc hstar =>
      hw x c hxc (fun i t => z c t i)
        (fun i t => (hz c t i).trans (pow_le_pow_right₀ (by norm_num) hM)) hstar)
  refine ⟨Z,hZ.mono ((Nat.le_self_pow (by decide : 5 ≠ 0) N).trans hBudget),
    ht.mono hBudget ?_⟩
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (hD.le.trans hD')) hη

theorem compose (hr : Reduction k j a b) (ha : AfterReduction k j a b) :
    ForwardII k j a b := by
  obtain ⟨C,hC,R⟩ := hr
  obtain ⟨D,hD,A⟩ := ha
  refine ⟨C*D,Nat.mul_pos hC hD,?_⟩
  intro L hL
  obtain ⟨P,hP⟩ := R L hL
  obtain ⟨Q,hQ⟩ := A (L^C) (hL.trans (Nat.le_self_pow (by omega) _))
  refine ⟨max P Q,?_⟩
  intro p _ hp η hη hs g hg h
  have h₀ := (eps_pos _).le.trans hη
  have hscale : (↑(C*D) : ℝ)*η = D*(C*η) := by push_cast; ring
  rw [hscale] at hs
  have hη' : 0 ≤ C*η := mul_nonneg (Nat.cast_nonneg _) h₀
  have hr := hP ((le_max_left _ _).trans hp) hη
    ((le_mul_of_one_le_left hη' (by exact_mod_cast hD)).trans hs) g hg
  rw [pow_mul L C D,hscale]
  exact hQ ((le_max_right _ _).trans hp) hη' hs g hr h

end ForwardII

theorem forwardII_of_reduction (k j a b : ℕ) (hj : 1 ≤ j) (hjk : j+1 < k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : ForwardII.Reduction k j a b) :
    ForwardII k j a b :=
  ForwardII.compose hr (ForwardII.after_reduction (by omega) (carry k j a b hj hjk ha hb))

#print axioms ForwardII.after_reduction
#print axioms ForwardII.compose
#print axioms forwardII_of_reduction
end Cyclic.Orders.Agreement
end
