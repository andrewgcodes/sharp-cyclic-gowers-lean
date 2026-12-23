import OrdersRectFlagPrepare
import OrdersRectFlagFourth
import OrdersShortFlagObsOps

/-! The finite probability space of masks is fixed simultaneously for
all successful steps. Only the compensating scalar, which disappears
from the final fourth powers, depends on the individual step tuple. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset NearFour NearFour.Exact Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open Coherence in
theorem masks_of_observation (r : ℕ) (hobs : Masked r) : MaskTheorem r := by
  obtain ⟨a,K,ha,hK,hprepare⟩ := prepare r hobs
  let C := K + K*a^r + K*a + 2*a + loss r*a
  have hKC : K ≤ C := by unfold C; omega
  have hblock : K*a^r ≤ C := by unfold C; omega
  have hbit : K*a ≤ C := by unfold C; omega
  have hwidth : 2*a ≤ C := by unfold C; omega
  have hfour : loss r*a ≤ C := by unfold C; omega
  refine ⟨C,hK.trans hKC,fun n hn => ?_⟩
  obtain ⟨R,hR⟩ := hprepare n hn
  refine ⟨R,?_⟩
  intro p m _ hp U Z₀ y P L E h
  obtain ⟨u,k,γ,V,ρ,w,H,j,F,hpred,hj,hF,he,hu,hO,hgood⟩ := hR hp h
  let B := a*n
  let M := 4*2^B+1
  have hM : 4*2^B < M := Nat.lt_succ_self _
  have hB : n ≤ B := Nat.le_mul_of_pos_left _ ha
  have hB' : B ≤ C*n := Nat.mul_le_mul_right _ (by omega)
  have hQ : loss r*B ≤ C*n := by
    rw [show B = a*n from rfl,←mul_assoc]
    exact Nat.mul_le_mul_right _ hfour
  have hk : k+m ≤ C*n := by
    have h' := Nat.mul_le_mul_right n hwidth
    rw [mul_assoc] at h'
    have h₁ := hpred.size
    have h₂ := h.lifts.size
    unfold B at hB
    omega
  refine ⟨Aux M m r,inferInstance,inferInstance,masks U P j V ρ,k+m,Fin.append γ U,
    box (Fin.append γ U) (loss r*B),F,fun i a => bounded hpred hj P i a,?_,hk,?_,hF,
    (eps_le hB').trans he,?_⟩
  · intro i q
    apply (hO i q).mono hKC
    · rw [mul_pow,←mul_assoc]
      exact Nat.mul_le_mul_right _ hblock
    · rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hbit
  · exact fun _ h => box_mono (mem_box.mp h) hQ
  · intro q hq
    obtain ⟨hpass,hHit,D,hD,hbound,halign⟩ := hgood q hq
    obtain ⟨c,hc⟩ := h.diff q (hF q hq)
    refine (eps_le hQ).trans ?_
    exact fourth (P := P) (L := L q) (c := c) (hn.trans hB) (h.lifts.size.trans hB)
      hpred hj hu hD halign hHit hpass hbound hM hc

#print axioms masks_of_observation
end Cyclic.Orders.Flag
end
