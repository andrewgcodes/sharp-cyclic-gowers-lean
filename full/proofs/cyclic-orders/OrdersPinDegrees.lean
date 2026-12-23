import OrdersPin

/-! An exceptional pair keeps its full peak bound when averaging
over the opposite vertex. The other two degree bounds are required
only where their opposite edge survives. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

namespace Degrees
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  {μ : Law A} {ν : Law B} {ρ : Law C}

def triangle (ν : Law B) (ρ : Law C) (g : B → C → ℝ) :=
  ν.avg fun b => ρ.avg (g b)

lemma marginal (ν : Law B) (ρ : Law C) (x : B → ℝ) (y : C → ℝ) (z g : B → C → ℝ)
    (hx : ∀ b, 0 ≤ x b) (h : ∀ b c, g b c ≤ x b * (y c * z b c))
    (hd : ∀ b, 0 < x b → ρ.avg (fun c => y c * z b c) ≤ 2) :
    triangle ν ρ g ≤ 2*ν.avg x := by
  rw [← Law.avg_smul]
  refine ν.avg_mono fun b _ => ?_
  apply (ρ.avg_mono (fun c _ => h b c)).trans
  rw [Law.avg_smul,mul_comm 2]
  rcases (hx b).eq_or_lt with he|hb
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (hd _ hb) hb.le

lemma slice (ν : Law B) (ρ : Law C) (x : B → ℝ) (y : C → ℝ) (z g : B → C → ℝ)
    (hx : ∀ b, 0 ≤ x b) (hy : ∀ c, 0 ≤ y c) (hg : ∀ b c, 0 ≤ g b c)
    (h : ∀ b c, g b c ≤ x b * y c * z b c)
    (hd : ∀ b, 0 < x b → ρ.avg (fun c => y c * z b c) ≤ 2)
    (he : ∀ c, 0 < y c → ν.avg (fun b => x b * z b c) ≤ 2) :
    (triangle ν ρ g)^2 ≤ 4*(ν.avg x * ρ.avg y) := by
  have hl := marginal ν ρ x y z g hx (by simpa only [mul_assoc] using h) hd
  have hr := marginal ρ ν y x (fun c b => z b c) (fun c b => g b c) hy
    (fun c b => by rw [←mul_assoc,mul_comm (y c)]; exact h _ _) he
  rw [triangle,ρ.avg_swap ν] at hr
  have h₀ : 0 ≤ triangle ν ρ g := ν.le_avg fun b _ => ρ.le_avg fun c _ => hg b c
  rw [sq]
  exact (mul_le_mul hl hr h₀ (h₀.trans hl)).trans_eq (by ring)

lemma swap_three (μ : Law A) (ν : Law B) (ρ : Law C) (f : A → B → C → ℝ) :
    (μ.avg fun a => ν.avg fun b => ρ.avg (f a b)) =
      ν.avg fun b => ρ.avg fun c => μ.avg fun a => f a b c := by
  rw [μ.avg_swap ν]
  exact ν.avg_congr fun b _ => μ.avg_swap ρ (fun a c => f a b c)

lemma average (μ : Law A) (ν : Law B) (ρ : Law C)
    (x : A → B → ℝ) (y : A → C → ℝ) :
    (μ.avg fun a => ν.avg (x a) * ρ.avg (y a)) =
      ν.avg fun b => ρ.avg fun c => μ.avg fun a => x a b * y a c := by
  rw [← swap_three μ ν ρ (fun a b c => x a b * y a c)]
  simp only [Law.avg_smul,Law.avg_mul]

theorem combined (μ : Law A) (ν : Law B) (ρ : Law C)
    (x : A → B → ℝ) (y : A → C → ℝ) (z : B → C → ℝ) (g : A → B → C → ℝ)
    (hx : ∀ a b, 0 ≤ x a b) (hy : ∀ a c, 0 ≤ y a c) (hg : ∀ a b c, 0 ≤ g a b c)
    (h : ∀ a b c, g a b c ≤ x a b * y a c * z b c)
    (hd : ∀ a b, 0 < x a b → ρ.avg (fun c => y a c * z b c) ≤ 2)
    (he : ∀ a c, 0 < y a c → ν.avg (fun b => x a b * z b c) ≤ 2)
    (F bad : B → C → ℝ) (D : ℝ)
    (hk : ∀ b c, μ.avg (fun a => x a b * y a c) ≤ 2*F b c + D^2 * bad b c) :
    (μ.avg fun a => triangle ν ρ (g a))^2 ≤
      4*(2*triangle ν ρ F + D^2 * triangle ν ρ bad) := by
  apply (μ.avg_sq _).trans
  apply (μ.avg_mono (fun a _ =>
    slice ν ρ (x a) (y a) z (g a) (hx a) (hy a) (hg a) (h a) (hd a) (he a))).trans
  rw [Law.avg_smul,average]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (ν.avg_mono (fun b _ => ρ.avg_mono fun c _ => hk b c)).trans
  simp only [triangle,Law.avg_add,Law.avg_smul,le_refl]

#print axioms combined
end Degrees
end Cyclic.Orders.Joint.Pin
end
