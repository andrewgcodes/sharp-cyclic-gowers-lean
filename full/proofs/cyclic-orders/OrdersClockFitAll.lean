import OrdersClockFitTags

/-! Both the digit list and the signed error list
work on the entire cyclic domain. Scaling is by a single positive
integer, independent of the argument. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)

variable {N : ℕ}
open NearFour.Three (box_add box_sub)



def Description (N : ℕ) (W : Vec d) (f : ZMod m → ℝ) :=
  ∃ (q r : ℕ) (z : ZMod m → Fin r → ℤ) (P : Vec r) (T : ZMod m → ℝ),
    1 ≤ q ∧ q ≤ 2^N ∧ Tuple N z ∧ Small N T ∧
    ∀ x, IBox N W (q • f x - (T x + eval P (z x)))

theorem globalize (h : Walks.Palette n (boxBalls e W) f) (hn : 1 ≤ n)
    (hp : Patch b W f) (hN : 2*n+3*b+e+2 ≤ N) : Description N W f := by
  obtain ⟨q,r,z,P,c,S,hq,hq',hz,hs,hx⟩ := hp
  have hh := palette hq' hz.2.2 hn h P
  have h' (x : ZMod m) (ha : S x) : IBox b W (rest q f P z x - c) := by
    unfold rest
    rw [← sub_add_eq_sub_sub,add_comm (eval P (z x))]
    exact hx x ha
  obtain ⟨T,hT,hg⟩ := extend hh hs h'
  refine ⟨q,r,z,P,T,hq,hq'.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    hz.mono (by omega),hT.mono (by omega),?_⟩
  intro x
  rw [add_comm (T x),sub_add_eq_sub_sub]
  exact (hg x).mono (by omega)

theorem cyclic :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n m d e : ℕ} [NeZero m], 2 ≤ n → e ≤ n →
      m ≤ 2^(n^2+1) → d ≤ 2^(48*n) →
      ∀ {W : Vec d} {f : ZMod m → ℝ},
      Walks.Palette n (boxBalls e W) f → Description (C*n) W f := by
  obtain ⟨C,hC,h⟩ := patch
  refine ⟨5+3*C,by omega,?_⟩
  intro n m d e _ hn he hm hd W f hf
  refine globalize hf (by omega) (h hn he hm hd hf) ?_
  rw [add_mul,mul_assoc]
  omega

#print axioms cyclic
end Cyclic.Orders.Joint.Digits
end
