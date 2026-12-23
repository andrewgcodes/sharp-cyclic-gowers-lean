import OrdersPinDegrees

/-! Bound all retained centre assignments. The two incident edges
are restricted by compatibility with the current centre, while the
exceptional opposite pair is charged at its unrestricted peak. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

namespace Degrees
variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

theorem multiple (μ : Law A) (ν : Law B) (ρ : Law C)
    (x : I → A → B → ℝ) (y : I → A → C → ℝ) (z : B → C → ℝ)
    (g : I → A → B → C → ℝ)
    (hx : ∀ i a b, 0 ≤ x i a b) (hy : ∀ i a c, 0 ≤ y i a c)
    (hg : ∀ i a b c, 0 ≤ g i a b c)
    (h : ∀ i a b c, g i a b c ≤ x i a b * y i a c * z b c)
    (hd : ∀ i a b, 0 < x i a b → ρ.avg (fun c => y i a c * z b c) ≤ 2)
    (he : ∀ i a c, 0 < y i a c → ν.avg (fun b => x i a b * z b c) ≤ 2)
    (F bad : B → C → ℝ) (D : ℝ)
    (hk : ∀ i b c, μ.avg (fun a => x i a b * y i a c) ≤ 2*F b c + D^2 * bad b c) :
    (∑ i, μ.avg fun a => triangle ν ρ (g i a))^2 ≤
      4*(Fintype.card I:ℝ)^2*(2*triangle ν ρ F + D^2 * triangle ν ρ bad) := by
  let m := fun i => μ.avg fun a => triangle ν ρ (g i a)
  have hs : (∑ i, m i)^2 ≤ (Fintype.card I:ℝ) * ∑ i, m i^2 := by
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) m
  have ht := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    combined μ ν ρ (x i) (y i) z (g i) (hx i) (hy i) (hg i) (h i) (hd i) (he i)
      F bad D (hk i)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  exact (hs.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))).trans_eq (by ring)

def gate (u : Prop) : ℝ := if u then 1 else 0

theorem charge (μ : Law A) (x : A → ℝ) (y : A → ℝ)
    {D : ℝ} {F bad : Prop} (hx : ∀ a, 0 ≤ x a ∧ x a ≤ D)
    (hy : ∀ a, 0 ≤ y a ∧ y a ≤ D)
    (u v : A → Prop) (hs : ∀ a, u a → v a → F)
    (h : ¬ bad → μ.avg (fun a => x a*y a) ≤ 2) :
    μ.avg (fun a => (gate (u a)*x a) * (gate (v a)*y a)) ≤ 2*gate F + D^2 * gate bad := by
  have hn : 0 ≤ gate F := by unfold gate; split <;> norm_num
  have hb : 0 ≤ gate bad := by unfold gate;split <;> norm_num
  have he : 0 ≤ 2*gate F + D^2*gate bad := by positivity
  by_cases hbad : bad
  · have hd : D^2 ≤ 2*gate F + D^2*gate bad := by
      rw [show gate bad = 1 from if_pos hbad,mul_one]
      exact le_add_of_nonneg_left (by positivity)
    apply μ.avg_of_le
    intro a _
    simp only [gate,if_pos hbad] at hd he ⊢
    split
    · split
      · rw [one_mul,one_mul]
        exact (mul_le_mul (hx a).2 (hy a).2 (hy a).1 ((hx a).1.trans (hx a).2)).trans
          ((sq D).ge.trans hd)
      simp only [zero_mul,mul_zero];exact he
    simp only [zero_mul];exact he
  by_cases hf : F
  · rw [show gate bad = 0 from if_neg hbad,show gate F = 1 from if_pos hf]
    rw [mul_zero,add_zero,mul_one]
    apply le_trans _ (h hbad)
    apply μ.avg_mono
    intro a _
    have H := mul_nonneg (hx a).1 (hy a).1
    unfold gate
    split <;> split <;> simp [H]
  refine μ.avg_of_le fun a _ => ?_
  rcases em (u a) with hu|hu
  · rw [show gate (v a) = 0 from if_neg (fun hv => hf (hs a hu hv)), zero_mul,mul_zero]
    exact he
  rw [show gate (u a) = 0 from if_neg hu,zero_mul,zero_mul]
  exact he

#print axioms charge
#print axioms multiple
end Degrees
end Cyclic.Orders.Joint.Pin
end
