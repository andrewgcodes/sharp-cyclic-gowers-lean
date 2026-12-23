import OrdersControlPure
import OrdersTorus

/-! Pure two-step slice projection with the finite selection
and sampling inputs discharged on the full ambient torus. -/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory
set_option autoImplicit false

theorem pure_torus (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → ∀ f : Torus d → Torus d → ℂ,
      Measurable (Function.uncurry f) → (∀ a x, ‖f a x‖ ≤ 1) →
      (∀ a y, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Gowers.delta y (f a) x = c * Gowers.delta a (f y) x) →
      eps n ≤ (∫ a, ‖avg (haar d) k (f a)‖ ∂haar d) →
        ∃ (u : ℕ) (K : Primitive d u), d-u ≤ C*n^C ∧
          eps (C*n) ≤ ∫ a, ∑' l, power (haar d) K.torus (f a) l ^ 2 ∂haar d := by
  obtain ⟨C,hC,h⟩ := pure_project k hk (fun j _ => picks j)
  refine ⟨C,hC,?_⟩
  intro n d hn f hf hb ht he
  exact h hn (haar d) (samples_haar d) (AddMonoidHom.id (Torus d)) measurable_id f hf hb ht he

#print axioms pure_torus
end Cyclic.Orders.Toral
