import OrdersDropInput
import OrdersDropControls

/-! Sharp rank, §§4a–4b. The lower-order input is used only on the slices
and defect prototypes of the original table. -/

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

theorem reduce (m r K : ℕ) (hK : 1 ≤ K) (ih : Lower m r K) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type}
      [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (F : Table H V (m+1) r), B (m+1) r n F → Result (m:=m) C n F := by
  let s := m+r+1
  let K₁ := inputCost s K
  let C := controlCost s K₁
  have hk : K ≤ K₁ := by
    have h : 1 ≤ mult s := by unfold s; rw [mult]; omega
    have h' := Nat.le_mul_of_pos_left K h
    unfold K₁ inputCost
    omega
  have hc : K₁ ≤ C := by unfold C controlCost; omega
  refine ⟨C,hK.trans (hk.trans hc),?_⟩
  intro n hn H V _ _ _ _ _ F hF
  obtain ⟨L,hL,U,_,_,_,T,A,M,hU,hT,hA,hM⟩ := commonInput ih hn F hF
  obtain ⟨d⟩ := dataOf (T:=T) (M:=M) (A:=A) F hF L hM
  obtain ⟨c,_⟩ := control d hn (show 1 ≤ s by unfold s; omega) (hK.trans hk) hU hA
  exact ⟨L,hL.trans (Nat.mul_le_mul_right _ hc),U,Fin s → V,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,T,A,M,
    hU.trans (Nat.mul_le_mul_right _ hc),hT.mono (Nat.mul_le_mul_right n hc),
    fun a ha => (hM a ha).mono (Nat.mul_le_mul_right n hc),⟨c⟩⟩

#print axioms reduce
end Cyclic.Orders.Drop
end
