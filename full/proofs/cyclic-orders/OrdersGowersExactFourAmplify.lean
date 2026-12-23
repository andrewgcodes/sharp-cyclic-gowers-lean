import OrdersGowersExactFourMass

/-! Use one kernel for both Cauchy steps. Its width is chosen before
the shifts and before any defect pattern is fixed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r j : ℕ} [Fact (Nat.Prime p)] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {f : ZMod p → ℝ} {V : Index p → Form m}

def Amplify : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {p m r j : ℕ} [Fact (Nat.Prime p)],
    2 < p → 2 ≤ j → m+r ≤ 2^j → ∀ {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
      {f : ZMod p → ℝ} {V : Index p → Form m}, Glue.unit f → Strong j f γ χ V →
      (∃ s, Strong (C*j) f γ χ (proper V s)) ∧
      ∃ s t, Strong (C*j) f γ χ (diag (proper V s) t)

theorem amplify (hdoub : Doubling) (hk : Kernels) : Amplify := by
  obtain ⟨c,_,hk⟩ := hk
  let C := 100*c+100
  refine ⟨C,by unfold C; omega,?_⟩
  intro p m r j _ hp hj hd γ χ f V hf h
  have hd' := hd.trans (Nat.pow_le_pow_right (by decide) (by omega : j ≤ 100*j))
  obtain ⟨w,hw⟩ := hk (by omega : 2 ≤ 100*j) hd' (Fin.append γ χ)
  have h₀ := mean_lower hw hf ((Nat.le_add_right _ _).trans hd) (by omega) h
  obtain ⟨s,hs⟩ := (hdoub hp γ w f hw.pos hw.mean hf V).2
  have h₁ := (pow_le_pow_left₀ (eps_pos _).le h₀ 4).trans hs
  rw [← eps_pow] at h₁
  obtain ⟨t,ht⟩ := (hdoub hp γ w f hw.pos hw.mean hf (proper V s)).1
  have h₂ := (pow_le_pow_left₀ (eps_pos _).le h₁ 4).trans ht
  rw [← eps_pow] at h₂
  have hdim {l : ℕ} (hh : j ≤ l) : m+r ≤ 2^l := hd.trans (Nat.pow_le_pow_right (by decide) hh)
  have hsize : C*j = 100*j+ c*(100*j) := by unfold C; ring
  constructor
  · refine ⟨s,?_⟩
    exact (mean_upper hw hf (hdim (by omega : j ≤ (2*j+1)*4)) (by omega) h₁).mono (by omega)
  refine ⟨s,t,?_⟩
  exact (mean_upper hw hf (hdim (by omega : j ≤ (2*j+1)*4*4)) (by omega) h₂).mono (by omega)

#print axioms amplify
end Cyclic.Orders.NearFour.Exact.Test
end
