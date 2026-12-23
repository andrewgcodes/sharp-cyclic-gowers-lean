import OrdersPromoteFlagSeries
import GowersShift

/-! Transfer fourth mass using the full expansion. Inside the box
every translate costs the same target mass. Outside it Parseval
charges only the discarded absolute coefficient mass. -/
noncomputable section
namespace Cyclic.Orders.Flag.Fraction
open Finset NearFour.Exact Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p m n : ℕ} [NeZero p] {U : Fin m → ZMod p} {c lam : NearFour.Vec m}
  {W : X p m → ℂ} {Q Q' : Finset (ZMod p)} {Γ : ZMod p} {F : ZMod p → ℂ}

lemma weighted_fourth {ι : Type} [Fintype ι] (w f : ι → ℂ) {T : ℝ} (ht : 0 < T)
    (h : ∑ i, ‖w i‖ ≤ T) :
    ‖∑ i, w i * f i‖^4 ≤ T^3 * ∑ i, ‖w i‖ * ‖f i‖^4 := by
  have hm : ∑ i, ‖w i‖/T ≤ 1 := by rw [← sum_div,div_le_iff₀ ht,one_mul];exact h
  have hj := weighted_power (fun i => ‖w i‖/T) (fun i => ‖f i‖)
    (fun i => by positivity) hm (fun i => norm_nonneg _) (by decide : 0 < 4)
  simp only [div_mul_eq_mul_div,← sum_div,div_pow] at hj
  have hn := norm_sum_le univ (fun i => w i*f i)
  simp only [norm_mul] at hn
  apply (pow_le_pow_left₀ (norm_nonneg _) hn _).trans
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < T^4)).mp
  apply hj.trans_eq
  field_simp

lemma shift_formula {phase : ℂ}
    (he : ∀ x, (∀ i, |center (U i*x)-c i| ≤ 1/16) →
      (∑ a, W a * chi (freq U a) x) = factor U lam x)
    (hs : ∀ x, F x ≠ 0 → ∀ j, |center (U j*x)-c j| ≤ 1/16) (Γ ν : ZMod p) :
    hat (fun x => phase * chi (-Γ) x * factor U lam x * F x) ν =
      phase * ∑ a, W a * hat F (Γ+ν+ -freq U a) := by
  simp only [hat,mul_expect,← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  by_cases hz : F x = 0
  · simp [hz]
  rw [← he x (hs _ hz),mul_sum,sum_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Cluster.chi_plus,Cluster.chi_plus,chi_neg_left,chi_neg_left,map_mul,map_mul,
    starRingEnd_self_apply]
  ring

lemma shift_inside (hQ : ∀ ν ∈ Q, ∀ ξ, InBox U (100*n) ξ → Γ+ν+ξ ∈ Q')
    {a : X p m} (ha : inside n a) :
    (∑ ν ∈ Q, ‖hat F (Γ+ν+ -freq U a)‖^4) ≤ ∑ ν ∈ Q', ‖hat F ν‖^4 := by
  let f := fun ν => Γ+ν+ -freq U a
  have hf : Function.Injective f := fun _ _ he => add_left_cancel (add_right_cancel he)
  have hh : Q.image f ⊆ Q' := by
    intro x hx
    obtain ⟨ν,hν,rfl⟩ := mem_image.mp hx
    exact hQ ν hν _ (inside_box _ ha)
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun ν => ‖hat F ν‖^4) hh
    (fun _ _ _ => by positivity)
  rwa [sum_image hf.injOn] at hs

lemma shift_any (hf : Bdd F) (Γ z : ZMod p) (Q : Finset (ZMod p)) :
    (∑ ν ∈ Q, ‖hat F (Γ+ν+z)‖^4) ≤ 1 := by
  let f := fun ν => Γ+ν+z
  have h : Function.Injective f := fun _ _ he => add_left_cancel (add_right_cancel he)
  have hs : ∑ ν ∈ Q, ‖hat F (f ν)‖^2 ≤ 1 := by
    rw [← sum_image h.injOn (f := fun ν => ‖hat F ν‖^2)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans (spectrum_mass hf)
  have hh := sum_sq_le_sq_sum_of_nonneg (s := Q) (f := fun ν => ‖hat F (f ν)‖^2)
    (fun _ _ => sq_nonneg _)
  simpa only [← pow_mul,one_pow] using hh.trans (pow_le_pow_left₀
    (sum_nonneg fun _ _ => sq_nonneg _) hs 2)

theorem upper {phase : ℂ} {T H : ℝ} (ht : 0 < T)
    (hw : ∑ a, ‖W a‖ ≤ T)
    (hH : (∑ a, if inside n a then 0 else ‖W a‖) ≤ H)
    (he : ∀ x, (∀ i, |center (U i*x)-c i| ≤ 1/16) →
      (∑ a, W a * chi (freq U a) x) = factor U lam x)
    (hp : ‖phase‖ ≤ 1) (hf : Bdd F)
    (hs : ∀ x, F x ≠ 0 → ∀ j, |center (U j*x)-c j| ≤ 1/16)
    (hQ : ∀ ν ∈ Q, ∀ ξ, InBox U (100*n) ξ → Γ+ν+ξ ∈ Q') :
    (∑ ν ∈ Q, ‖hat (fun x => phase * chi (-Γ) x * factor U lam x * F x) ν‖^4) ≤
      T^3 * (T * (∑ ν ∈ Q', ‖hat F ν‖^4) + H) := by
  let X := fun ν a => hat F (Γ+ν+ -freq U a)
  let M := ∑ ν ∈ Q', ‖hat F ν‖^4
  have hm : 0 ≤ M := sum_nonneg fun _ _ => by positivity
  have h₁ (ν) : ‖hat (fun x => phase * chi (-Γ) x * factor U lam x * F x) ν‖^4 ≤
      T^3 * ∑ a, ‖W a‖ * ‖X ν a‖^4 := by
    rw [shift_formula he hs,norm_mul]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hp) _).trans
      (weighted_fourth W (X ν) ht hw)
  refine (sum_le_sum (s := Q) fun ν _ => h₁ ν).trans ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hw hm) hH)
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [← mul_sum]
  by_cases ha : inside n a
  · rw [if_pos ha,add_zero]
    exact mul_le_mul_of_nonneg_left (shift_inside hQ ha) (norm_nonneg _)
  rw [if_neg ha]
  exact (mul_le_of_le_one_right (norm_nonneg _) (shift_any hf Γ _ Q)).trans
    (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) hm))

#print axioms upper
end Cyclic.Orders.Flag.Fraction
end
