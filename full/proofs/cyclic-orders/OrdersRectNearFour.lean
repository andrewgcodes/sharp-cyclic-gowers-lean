import OrdersRectNearFourTest
import OrdersRectNearFourClock

/-! The corrected absolute three-word test. The bound for the tags
and density is chosen before the requested word length and before
the first common box. The latter appears once in the capacity test. -/
noncomputable section
namespace Cyclic.Orders.NearFour
set_option autoImplicit false

open Three in
theorem triples (b : ℕ) (_hb : 1 ≤ b) (cap : RealCapacity b) : Triples b := by
  intro A hA
  let m := 1+8*b
  have hm : 0 < m := by unfold m; omega
  have hprice : 1 ≤ Three.price m := by unfold Three.price; omega
  refine ⟨Three.price m*A,Nat.mul_pos hprice hA,?_⟩
  intro L D hL hD
  let U := L+11*A+D+3
  obtain ⟨K,hK,hcap⟩ := cap U (by unfold U; omega)
  refine ⟨K,hK,?_⟩
  intro t ht
  have ht' : 0 < t^b := pow_pos (by omega) _
  refine ⟨2^(10*(A*t^b)+1),?_⟩
  intro p _ hp r d n₁ n₂ F Y h₁ h₂ P Z hd S
  have had : n₂+n₂+n₂+(n₂+n₂+n₂) ≤ U*t^b := by
    have h := Nat.mul_le_mul_right (t^b) (by unfold U; omega : 6*A ≤ U)
    rw [Nat.mul_assoc] at h
    omega
  have hcommon : d ≤ U*t^(b+1) :=
    hd.trans (Nat.mul_le_mul_right _ (by unfold U; omega))
  have hcap' : Three.Family m (U*t^b) (K*t^b) (n₂+n₂+n₂+(n₂+n₂+n₂)) d (K*t^(b+1)) :=
    fun {_} _ _ => hcap t ht had hcommon
  have hlarge : L*t^b+11*(A*t^b)+3 ≤ U*t^b := by
    unfold U
    rw [add_mul,add_mul,add_mul,mul_assoc]
    omega
  have herr : D*t^b+3 ≤ U*t^b := by
    unfold U
    rw [add_mul,add_mul]
    omega
  refine ⟨K*t^(b+1),le_rfl,?_⟩
  rw [Nat.mul_assoc]
  exact Three.build P Z S hm (Nat.mul_pos hA ht') h₁ h₂ hp (Nat.mul_pos hL ht') hlarge
    herr hcap'

#print axioms triples
end Cyclic.Orders.NearFour
end
