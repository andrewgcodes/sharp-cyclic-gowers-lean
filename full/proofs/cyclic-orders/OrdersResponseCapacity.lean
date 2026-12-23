import OrdersResponseNoise
import OrdersDropNearFour

/-! A fixed number of independent private boxes and one shared box.
The retained rank is linear in the common rank and at most t times
the private rank. Polynomial side lengths are preserved. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Denom.Exact NearFour NearFour.Extract Sharp

theorem capacity (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {I : Type} [Fintype I] [Nonempty I] {d e : ℕ},
      d ≤ A*(t^b)^3 → e ≤ A*(t^b)^3 →
      ∀ (P : I → Fin d → ℝ) (W : Fin e → ℝ),
      ∃ (k : ℕ) (Y : Fin k → ℝ), k ≤ C*(1+e+d*t) ∧
        99/100 ≤ Cube.pr (fun a : Fin (draws b) → I => ∀ v,
          (∀ i, ∃ x y, IBox (A*t^b) (P (a i)) x ∧ IBox (A*t^b) W y ∧ x+y=v) →
          IBox (t^b) Y v) := by
  obtain ⟨C,N,_,hC⟩ := wide_noise b hb A ha
  obtain ⟨K,M,hK⟩ := wide_extract dualWidths (1+A+A) C
  refine ⟨K+1,max N M,by omega,?_⟩
  intro t ht hmax I _ _ d e hd he P W
  let n := t^b
  have htn : t ≤ n := Nat.le_self_pow (by omega) _
  have hn : 1 ≤ n := by omega
  have hr : 1+e+d*t ≤ (1+A+A)*n^4 := by
    rw [add_mul,add_mul,one_mul]
    refine Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ hn)
      (he.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hn (by decide))))) ?_
    exact (Nat.mul_le_mul hd htn).trans_eq (by unfold n;ring)
  obtain ⟨m,L,Q,U,hL,hQ,hU⟩ := integer_model P W
  obtain ⟨p,hp,hp'⟩ := modulus Q U n (A*n)
  let _ : NeZero p := ⟨hp.ne'⟩
  obtain ⟨Z,S,hH,hv,hs⟩ := hC t ht (le_of_max_le_left hmax) hd he
    (fun i j => red p (Q i j)) (fun j => red p (U j))
  obtain ⟨k,Y,hk,hY⟩ := hK n ((le_of_max_le_right hmax).trans htn) _ (by omega) hr Z hH L
  refine ⟨k,Y,hk.trans (Nat.mul_le_mul_right _ (Nat.le_succ K)),hs.trans (Cube.pr_mono ?_)⟩
  intro j hj v hh
  obtain ⟨z,hz,hz',hz''⟩ := transport hL hQ hU hp' hh
  rw [← hz]
  exact hY z hz' (hv _ (hj _ hz''))

#print axioms capacity
end Cyclic.Orders.Joint.Response
end
