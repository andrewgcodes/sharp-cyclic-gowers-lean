import U3PartnersPacking

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Predict
open Cube (len)
open Cyclic.Gowers (chi spectrum autocorrR hat)
set_option autoImplicit false
variable {n a b c d k p : ℕ} [NeZero p] {D E S T : Finset (ZMod p)}
  {V : Type} [AddCommGroup V] [DecidableEq V] {f : ZMod p → V}
  {γ : Fin d → ZMod p} {r : ℝ}

def tent (γ : Fin d → ZMod p) (r : ℝ) (x : ZMod p) := max (r - radius γ x) 0
def kernel (γ : Fin d → ZMod p) (r : ℝ) (x : ZMod p) :=
  tent γ r x / (𝔼 t, tent γ r t)

lemma tent_nn (γ : Fin d → ZMod p) (r : ℝ) (x : ZMod p) : 0 ≤ tent γ r x := le_max_right _ _

lemma positive (γ : Fin d → ZMod p) (hr : 0 < r) : 0 < 𝔼 x, tent γ r x :=
  expect_pos' (fun _ _ => tent_nn _ _ _) ⟨0,mem_univ _,by simp [tent,radius_zero,hr]⟩

lemma tent_lower (γ : Fin d → ZMod p) (_hr : 0 < r) :
    mass (inner γ r) * (r/2) ≤ 𝔼 x, tent γ r x := by
  rw [← ind_mass,expect_mul]
  apply expect_le_expect
  intro x _
  by_cases hx : x ∈ inner γ r
  · have h : radius γ x ≤ r/2 := (mem_filter.mp hx).2
    rw [ind,if_pos hx,one_mul]
    exact le_trans (by linarith) (le_max_left (r-radius γ x) 0)
  · rw [ind,if_neg hx,zero_mul]
    exact tent_nn _ _ _

lemma kernel_nn (γ : Fin d → ZMod p) (hr : 0 < r) (x : ZMod p) : 0 ≤ kernel γ r x :=
  div_nonneg (tent_nn _ _ _) (positive γ hr).le

lemma kernel_mean (γ : Fin d → ZMod p) (hr : 0 < r) :
    (𝔼 x, kernel γ r x) = 1 := by
  simp only [kernel,← expect_div]
  exact div_self (positive γ hr).ne'

lemma kernel_zero {x : ZMod p} (h : r ≤ radius γ x) : kernel γ r x = 0 := by
  rw [kernel,tent,max_eq_right (sub_nonpos.mpr h),zero_div]

lemma tent_change (γ : Fin d → ZMod p) (r : ℝ) (x y : ZMod p) :
    |tent γ r x - tent γ r y| ≤
      (ind (outer γ r) x + ind (outer γ r) y)*radius γ (x-y) := by
  by_cases h : x ∈ outer γ r ∨ y ∈ outer γ r
  · have h₁ : 1 ≤ ind (outer γ r) x + ind (outer γ r) y := by
      rcases h with h|h
      · exact le_add_of_le_of_nonneg (by simp [ind,h]) (ind_nn _ _)
      · exact le_add_of_nonneg_of_le (ind_nn _ _) (by simp [ind,h])
    apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) h₁)
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    change _ ≤ radius γ (x-y)
    rw [radius_sub]
    exact abs_norm_sub_norm_le _ _
  · obtain ⟨h₁,h₂⟩ := not_or.mp h
    have h₃ : r ≤ radius γ x := le_of_not_gt fun h => h₁ (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h₄ : r ≤ radius γ y := le_of_not_gt fun h => h₂ (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [ind,h₁,h₂,tent,max_eq_right (sub_nonpos.mpr h₃),max_eq_right (sub_nonpos.mpr h₄)]

lemma mean_sub (f : ZMod p → ℝ) (x : ZMod p) : (𝔼 u, f (x-u)) = 𝔼 u, f u :=
  Fintype.expect_equiv (Equiv.subLeft x) _ _ fun _ => rfl

def Smooth (γ : Fin d → ZMod p) (L : ℝ) (f : ZMod p → ℝ) : Prop :=
  ∀ x y, (𝔼 u, |f (x-u) - f (y-u)|) ≤ L*radius γ (x-y)

theorem smooth_kernel (γ : Fin d → ZMod p) (hr : 0 < r) :
    Smooth γ (4*64^d/r) (kernel γ r) := by
  intro x y
  have hp := positive γ hr
  have h (u : ZMod p) (_ : u ∈ univ) := tent_change γ r (x-u) (y-u)
  have hu := expect_le_expect h
  simp only [sub_sub_sub_cancel_right,← expect_mul,expect_add_distrib,mean_sub,ind_mass] at hu
  have hmass : mass (outer γ r) + mass (outer γ r) ≤ (4*64^d/r)*(𝔼 t, tent γ r t) := by
    have hh := packing γ hr
    have h' := mul_le_mul_of_nonneg_left (tent_lower γ hr) (by positivity : (0:ℝ) ≤ 4*64^d/r)
    apply le_trans _ h'
    rw [show 4*64^d/r * (mass (inner γ r) * (r/2)) = mass (inner γ r)*64^d +
      mass (inner γ r)*64^d by field_simp; ring]
    exact add_le_add hh hh
  simp only [kernel,← sub_div,abs_div,abs_of_pos hp,← expect_div]
  rw [div_le_iff₀ hp,mul_right_comm (4*64^d/r)]
  exact hu.trans (mul_le_mul_of_nonneg_right hmass (norm_nonneg _))

#print axioms smooth_kernel

end Cyclic.U3.Predict
end
