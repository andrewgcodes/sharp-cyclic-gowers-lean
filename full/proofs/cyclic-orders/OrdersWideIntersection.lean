import OrdersWideExtract

/-! Transfer the simultaneous estimate to the original
real generators. Each good tuple supports all choices of the live
scalar after seeing the tuple. -/
noncomputable section
namespace Cyclic.Orders.Joint.Wide
open Finset
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {t b n A d d₀ : ℕ}

open Cyclic.Orders.NearFour.Extract (integer_model modulus transport)
open Sharp (red)

theorem intersection (b : ℕ) (hb : 1 ≤ b) : Intersection b := by
  intro A ha
  obtain ⟨C,N,_,hC⟩ := finite b hb A ha
  obtain ⟨K,M,hK⟩ := extract_four dualWidths (1+A+A) C
  refine ⟨K+1,max N M,by omega,?_⟩
  intro n t hn ht htn hnt I _ _ d d₀ hd he P W
  have hr := rank (by omega : 1 ≤ n) htn hd he
  obtain ⟨m,L,Q,U,hL,hQ,hU⟩ := integer_model P W
  obtain ⟨p,hp,hp'⟩ := modulus Q U n (A*n)
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨Z,S,hH,hv,hs⟩ := hC (le_of_max_le_left hn) ht htn hnt hd he
    (fun i j => red p (Q i j)) (fun j => red p (U j))
  obtain ⟨k,Y,hk,hY⟩ := hK n (le_of_max_le_right hn) _ (by omega) hr Z hH L
  refine ⟨k,Y,hk.trans (Nat.mul_le_mul_right _ (Nat.le_succ K)),hs.trans (Cube.pr_mono ?_)⟩
  intro j hj v hv'
  obtain ⟨z,hz,hz',hz''⟩ := transport hL hQ hU hp' hv'
  rw [← hz]
  exact hY z hz' (hv _ (hj _ hz''))

#print axioms intersection
end Cyclic.Orders.Joint.Wide
end
