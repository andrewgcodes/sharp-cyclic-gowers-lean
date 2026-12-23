import OrdersGowersFlagSym
import OrdersBracketFlagPhase

/-! A single measured graph produces a symmetric packet on the same
lists of active and passive characters, for every fixed order. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open NearFour (Vec)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

theorem symmetrize (r : ℕ) (hr : 2 ≤ r) : Symmetrize r := by
  obtain ⟨B,hB,amp⟩ := Freeze.amplify r (by omega) NearFour.Exact.kernels
  intro A hA
  let C := B*(phaseCost r*(B*((r+5)*A)))
  have h₁ : 1 ≤ (r+5)*A := Nat.mul_pos (by omega) hA
  have hC : 1 ≤ C := Nat.mul_pos hB (Nat.mul_pos (phaseCost_pos _) (Nat.mul_pos hB h₁))
  refine ⟨C,hC,?_⟩
  intro p m d t _ hp ht hd f γ χ Z T b E ξ hf h
  let n := A*t^2
  let j := (r+5)*n
  have hn : 2 ≤ n := (ht.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
    (Nat.le_mul_of_pos_left _ hA)
  have hnj : n ≤ j := Nat.le_mul_of_pos_left _ (by omega)
  have hj : n*4 ≤ j := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right n (by omega)
  have hdim := Freeze.size r ht hA h.lifts.size hd hr
  have hs := (h.strong hn).mono hj
  have hz := NearFour.PairProof.lift_up h.lifts hnj
  obtain ⟨T',s,hsymm,hst⟩ := Freeze.symmetric_mass hr hp (phase_jensen hr hp)
    hB amp (hn.trans hnj) hdim hf hz T b h.proper hs
  have hcost : B*(phaseCost r*(B*j)) = C*t^2 := by unfold C j n; simp only [Nat.mul_assoc]
  rw [hcost] at hst
  have hc : n ≤ C*t^2 := by
    rw [← hcost]
    exact hnj.trans ((Nat.le_mul_of_pos_left _ hB).trans
      ((Nat.le_mul_of_pos_left _ (phaseCost_pos r)).trans (Nat.le_mul_of_pos_left _ hB)))
  obtain ⟨E',ξ',hout⟩ := Freeze.extract (Nat.mul_pos hC (by positivity)) hf
    (NearFour.PairProof.lift_up h.lifts hc) h.char h.clock T' s hsymm hst
  exact ⟨T',s,E',ξ',hout⟩

#print axioms symmetrize
end Cyclic.Orders.Flag
end
