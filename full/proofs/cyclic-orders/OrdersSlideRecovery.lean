import OrdersSlideRank

/-! Exact pointwise recovery in a common family of small
lifts. The family can be chosen before the residual is given. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}


theorem recover (h : Test.Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hs : 2*k+4 ≤ s) (hq : horizon k s ≤ q) :
    ∃ r : ℕ, k*r ≤ J ∧ ∃ (v : I → Vec r) (L : Fin r → Z m →+ ℝ),
      (∀ i j, |v i j| ≤ 3*eps s) ∧ (∀ i j, quotient (v i j) = quotient (L j (A i))) ∧
      ∀ F : I → ℝ, F o = 0 → (∀ w, Tests A q w → eval F w = 0) →
        ∃ c : Vec r, ∀ i, F i = ∑ j, c j * v i j := by
  obtain ⟨r,b,hb,hi,he⟩ := basis A s
  have hr := small_rank h hk hs (by unfold horizon at hq;omega) b hb hi
  choose L hL using fun j => (hb j).2
  refine ⟨r,hr,fun i j => b j i,L,fun i j => (hb j).1 i,fun i j => hL j i,?_⟩
  intro F hf hz
  obtain ⟨c,hc⟩ := he F (exact_span h ho hk hq hf hz)
  refine ⟨c,fun i => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc i

#print axioms recover
end Cyclic.Orders.Joint.Slide
end
