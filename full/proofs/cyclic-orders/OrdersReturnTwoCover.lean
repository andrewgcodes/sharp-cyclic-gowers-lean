import OrdersReturnTwoRate

/-! Restore the complete two-variable table. The
integer coefficients are polynomially bounded. Only the final
generators are rescaled by the two common denominators. -/
noncomputable section
namespace Cyclic.Orders.Joint.ReturnTwo
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Stencil (GoodRows)
open Ordered (D Row)
open Denom.Exact (ev)
open Stack (Family uncurryRow)
variable {a s N : ℕ} {W : Vec d} {V : Vec m} {f : ZMod p → ZMod p → ℝ}
    {S : ZMod p → Prop} {o : ZMod p}


open Stencil (bits charge)
open NearFour.PairProof (Surface)
variable {B C J K : ℕ} {Q : Row 2 (ZMod p) ℝ}

omit [NeZero p] in
lemma eta (Q : Row 2 (ZMod p) ℝ) (x : Fin 2 → ZMod p) :
    uncurryRow Q (x 0) (x 1) = Q x := by
  unfold uncurryRow
  apply congrArg Q
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 4000000 in
theorem recover (hn : 2 ≤ n) (hd : d ≤ n^3) (he : e ≤ n) (hl : l ≤ n^2)
    (hp : p ≤ 2^(l+1)) (hK : Meet.tagCost J ≤ K)
    (R : Digits.Pair B C J (4*K) n e W Q)
    {X : AxisFamily (K*n) (Meet.lift R.readout.z)} (hX : Meet.Bounded _ X)
    {u : ℕ} (hu : u = C*n^3) {U : Vec (u+u+u+u)}
    (L : Surface (Meet.tagCost J*n) n X (Meet.scaled R) U) :
    ∃ (g : Row 2 (ZMod p) ℝ) (r : ℕ) (Y : Vec r),
      D 2 (side K*n) g ∧ r ≤ rank K C*n^3 ∧
      ∀ x, IBox (side K*n) Y (Q x - g x) := by
  have hK' : 1 ≤ K := by unfold Meet.tagCost at hK;omega
  have hk : n ≤ K*n := Nat.le_mul_of_pos_left _ hK'
  obtain ⟨S,o,m,hm,V,hv⟩ := Stencil.rows L (by omega) hk
    (hl.trans (Nat.pow_le_pow_left hk _)) hp hX
  obtain ⟨V',hv'⟩ := unscale (f:=uncurryRow Q) R.readout.lo X.dpos hv
  obtain ⟨h₁,h₂,h₃⟩ := payments (show 1 ≤ n by omega) he hK' (Nat.mul_le_mul_right n hK)
  obtain ⟨g,hg,hh⟩ := restore R.family hv'.1 (partial_return hv') h₁ h₂
  refine ⟨g,d+m,Fin.append W V',hg,fee hd X.size hu hm,?_⟩
  intro x
  have h := (hh x).mono h₃
  rwa [eta] at h

#print axioms recover
end Cyclic.Orders.Joint.ReturnTwo
end
