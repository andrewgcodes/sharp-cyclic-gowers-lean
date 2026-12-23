import OrdersClockCodeLocal

/-! One block of the prime lift gives an exact
formula on a popular part of the small cycle. The integer tuple
has a regular extension to the whole cycle. -/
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



set_option maxHeartbeats 2300000 in
theorem local_formula (h : Walks.Palette n (boxBalls e W) f)
    (hr : Reads (n+1+e) b W f) {a : Fin r → ℕ} {z : ZMod m → Fin r → ℤ}
    (hz : Radix k a z) {N : ℕ}
    (hb : 2*n+e+5*b+6*k+9 ≤ N) :
    Patch N W f := by
  obtain ⟨p,hp,_,y,u,S,hS,q,l,Z,c,L,hq,hq',hZ,hh⟩ := hr
  obtain ⟨w,β,P,hw,he⟩ := measure hZ hz y
  obtain ⟨t,R,ht⟩ := recover c L β P W
  obtain ⟨Q,hQ⟩ := h
  choose j hj using fun x => hQ x u
  obtain ⟨i,hi⟩ := Return.pigeon S j hS
  refine ⟨q,r+l,w,R,t-q • f u + q • Q i,_,hq,
    hq'.trans (Nat.pow_le_pow_right (by decide) (by omega)),hw.mono (by omega),
    (eps_le (by omega)).trans hi,?_⟩
  intro x hx
  obtain ⟨hx,hj'⟩ := hx
  have h₀ := hh x hx
  rw [he] at h₀
  have h₁ := Walks.from_radius (hj x) ((Nat.lt_two_pow_self (n:=n)).le)
  rw [hj'] at h₁
  exact (unshift hq' h₁ (ht hw.1 (hw.2.1 x) h₀)).mono (by omega)

#print axioms local_formula
end Cyclic.Orders.Joint.Digits
end
