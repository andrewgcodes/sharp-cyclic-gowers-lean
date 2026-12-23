import OrdersControlNear
import OrdersNetworkNear
import OrdersDescentChord
import OrdersGowersCompletion
import OrdersPeel

/-! A common restriction for the all-slots argument. The completed
dimension is fixed before the group, the density and the labels. -/
noncomputable section
namespace Cyclic.Orders.Near
open Finset Sharp Module
open scoped Classical
set_option autoImplicit false

theorem near_sparse (k : ℕ) {ε : ℝ} (he : 0 < ε) : NearSparse k ε := by
  obtain ⟨d,hd,geo⟩ := geometric k ε he
  obtain ⟨a,ha,complete⟩ := completion (k+1) d (by omega) hd
  obtain ⟨b,hb,h⟩ := geo (2*a)
  let C := b + 2*(2*a)
  refine ⟨C,by unfold C; omega,?_⟩
  intro n hn H V _ _ _ _ A q hA
  obtain ⟨ν,hs,hkl,hstar⟩ := optimize d (full (k+1) A q) (complete hn A q hA)
  have hd' : ν.KL (Law.unif _) ≤ ((2*a:ℕ):ℝ)*n := by
    push_cast at hkl ⊢
    exact hkl.trans (by rw [mul_assoc])
  obtain ⟨R,hR,hbound⟩ := h hn ν A q hs hd' hstar ∅
  have hf := slot_support (slot_uniform (∅ : Word d)) hd'
  refine ⟨_,?_,(eps_le (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))).trans hf,_,hR,?_⟩
  · intro x hx
    obtain ⟨ω,hω,rfl⟩ := (ν.map_support _ _).mp hx
    exact (hs ω hω).1 ∅
  · exact hbound.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity))

#print axioms near_sparse
end Cyclic.Orders.Near
end
