import OrdersStackFirst

/-! The two-variable ordered chain provides the rows,
prototypes, and tagged pointwise errors used by the first test.
It works over any finite abelian domain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stack
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}



open Ordered (Row slice)
open Coefficients (chain)
variable [AddCommGroup H]

def uncurryRow (F : Row 2 H ℝ) (x y : H) := F (Fin.cons x (Fin.cons y Fin.elim0))

omit [Fintype H] in
theorem family {F : Row 2 H ℝ} (hf : chain (boxBalls e W) 2 n F) :
    Nonempty (Family n W e (uncurryRow F)) := by
  obtain ⟨hrows,P,hP,h⟩ := hf
  choose k hk using h
  have htags (a b : H) : ∃ (f : Idx n → ℝ) (j : H → Idx n), ∀ x, IBox (n+e) W
      (uncurryRow F a x + uncurryRow F b x - uncurryRow F (a+b) x -
        P (k a b) (Fin.cons x Fin.elim0) - f (j x)) := by
    obtain ⟨g,hg⟩ := hk a b
    choose j hj using hg
    refine ⟨fun i => g i Fin.elim0,j,?_⟩
    intro x
    exact Walks.from_radius (W:=W) (e:=e) (t:=n) (hj x) Nat.lt_two_pow_self.le
  choose g j hq using htags
  exact ⟨⟨fun a => Walks.from_chain (F:=slice F a) (hrows a),
    fun i y => P i (Fin.cons y Fin.elim0),fun i => Walks.from_chain (F:=P i) (hP i),
    k,j,g,hq⟩⟩

#print axioms family
end Cyclic.Orders.Joint.Stack
end
