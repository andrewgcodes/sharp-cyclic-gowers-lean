import OrdersLowerCompanionVector
import OrdersRectCompanion

/-! Theorem 1.4. One explicit unbounded sequence of K works for both
ambient groups and the scalar label. The sequence itself is independent
of the real exponent used in the subset and progression thresholds. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

theorem examples_at {t m : ℕ} (ht : 0 < t) (hm : 0 < m) (C : ℝ) (hC : 1 ≤ C) :
    SharpExamples (t+1) C (largeK (t+1) (t*m)) := by
  obtain ⟨S,hS,hbig⟩ := choose_side t (largeK (t+1) (t*m)) C
  have hn := Nat.mul_pos ht hm
  have hb : 0 < 4*S := by positivity
  obtain ⟨g⟩ := product_grid (t*m) S hS
  obtain ⟨p,hp,hlo,hhi,⟨f⟩⟩ := prime_grid (t*m) S hn hS
  let _ : NeZero (4*S) := ⟨hb.ne'⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have he : Fintype.card (Fin (t*m) → ZMod (4*S)) = (4*S)^(t*m) := by
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  have hv := g.vector ht hm hS hbig he.ge (he.le.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hu := f.vector ht hm hS hbig (by rw [ZMod.card]; exact hlo.le)
    (by rw [ZMod.card]; exact hhi.le)
  obtain ⟨q,hq⟩ := hu.scalar hC (largeK_pos _ _) (by rw [f.card]; positivity)
  exact ⟨t*m,4*S,p,m^t,hn,by positivity,dvd_mul_right _ _,hlo,hhi,hb,hp,
    ⟨g.A,_,hv⟩,⟨f.A,_,q,hu,hq⟩⟩

theorem sharpness_uniform (k : ℕ) (hk : 2 ≤ k) (K₀ : ℕ) :
    ∃ K : ℕ, K₀ < K ∧ 2 ≤ K ∧ ∀ C : ℝ, 1 ≤ C → SharpExamples k C K := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, k = t+1 := ⟨k-1,by omega⟩
  have ht : 0 < t := by omega
  have hm : 0 < K₀+1 := by omega
  exact ⟨largeK (t+1) (t*(K₀+1)),(Nat.lt_succ_self _).trans (largeK_gt ht _),
    largeK_ge_two _ _,examples_at ht hm⟩

theorem sharpness (k : ℕ) (hk : 2 ≤ k) (C : ℝ) (hC : 1 ≤ C) (K₀ : ℕ) :
    ∃ K : ℕ, K₀ < K ∧ 2 ≤ K ∧ SharpExamples k C K := by
  obtain ⟨K,h₀,h₂,h⟩ := sharpness_uniform k hk K₀
  exact ⟨K,h₀,h₂,h C hC⟩

#print axioms examples_at
#print axioms sharpness_uniform
#print axioms sharpness
end Cyclic.Orders.Companion
end
