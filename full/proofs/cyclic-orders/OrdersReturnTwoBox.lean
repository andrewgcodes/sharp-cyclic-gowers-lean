import OrdersReturnTwoCover

/-! The entire ordered pair is a sum of an ordered
tag and an actual polynomial-side progression of cubic rank, with
constants chosen before the scale and the modulus. -/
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


open NearFour.Exact.Spectral (boxBalls)

def Boxes (N L R : ℕ) :=
  ∀ {n e d l : ℕ}, N ≤ n → 2 ≤ n → d ≤ n^3 → e ≤ n → l ≤ n^2 →
  ∀ {W : Vec d} {F : Row 2 (Spread.Cycle l) ℝ},
    Coefficients.chain (boxBalls e W) 2 n F →
    ∃ (g : Row 2 (Spread.Cycle l) ℝ) (r : ℕ) (Y : Vec r),
      D 2 (L*n) g ∧ r ≤ R*n^3 ∧ ∀ x, IBox (L*n) Y (F x - g x)

theorem boxes : ∃ N L R, Boxes N L R := by
  obtain ⟨J,K,B,C,N,_,hK,_,_,h⟩ := Meet.pair
  refine ⟨N,side K,rank K C,?_⟩
  intro n e d l hN hn hd he hl W F hf
  obtain ⟨Q,X,U,hX,⟨T⟩⟩ := h hN hn hd he hl hf
  have hp : 2*2^l ≤ (2:ℕ)^(l+1) := (pow_succ' _ _).symm.le
  exact recover hn hd he hl hp hK Q hX (u:=C*n^3) rfl T

theorem compact_two :
    ∃ N c : ℕ, 1 ≤ c ∧ Spread.Compact 2 N c := by
  obtain ⟨N,L,R,h⟩ := boxes
  let c := L + (4+L)*R + 1
  refine ⟨N,c,by unfold c;omega,?_⟩
  intro n l d e hN hn hl hd he W F hF
  obtain ⟨g,r,Y,hg,hr,hY⟩ := h hN hn hd he hl hF
  have hc : (2*n+L*n+2)*r ≤ c*n^4 := by
    have ht : 2*n+L*n+2 ≤ (4+L)*n := by rw [add_mul];omega
    apply (Nat.mul_le_mul ht hr).trans
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (n^4)
      (show (4+L)*R ≤ c by unfold c;omega))
  exact ⟨g,IBox (L*n) Y,hg.mono (Nat.mul_le_mul_right n (by unfold c;omega)),
    (Walks.count n (L*n) Y).mono le_rfl hc,hY⟩

#print axioms boxes
#print axioms compact_two
end Cyclic.Orders.Joint.ReturnTwo
end
