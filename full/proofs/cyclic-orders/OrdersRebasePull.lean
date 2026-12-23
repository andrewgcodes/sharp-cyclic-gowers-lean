import OrdersRebaseBlockClass

/-! One clock and one constant coordinate in each input
suffice to recover the actual translated cutoff product.
The equality is pointwise on the full original modulus. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open Shear (CubicForm QuadraticForm GuardedPair Based value)
open Gowers
open NearFour (blockIndex)
variable {N p n C P : ℕ} [NeZero N] {X : ZMod p → Vec r} {Y : ZMod p → Vec s} {w : ZMod p → ℂ}


theorem based_pull (h : GuardedPair B X Y w) (t : ZMod N) (q : ℕ)
    (F : CubicForm r) (H : QuadraticForm s) :
    ∃ (U : ZMod N → Vec (r+2)) (V : ZMod N → Vec (s+2)) (W : ZMod N → ℂ)
      (F' : CubicForm (r+2)) (H' : QuadraticForm (s+2)),
      Based (32*B) U V W ∧ Shear.HasClock V ∧
      pullTest t q (value F H X Y w) = value F' H' U V W := by
  let f := blockIndex p t q
  let θ : ZMod N → ℝ := fun x => cutoff (x-t)
  have hg : Common B X Y w := ⟨h.one,h.left_bound,h.right_bound,h.stable⟩
  obtain ⟨a,R,hR⟩ := raised_block h.left t q
  obtain ⟨a',S,hS⟩ := raised_block h.right t q
  have ht : ∀ x y, Taper (clocks t x) (clocks t y) (θ x) (θ y) :=
    fun x y => single_taper (x-t) (y-t)
  have hz : ∀ x, ‖clocks t x‖ ≤ 1 := fun x => single_bound (x-t)
  have hm := (hg.comp f).raise (by decide : 1 ≤ 2) hz (bias_bound t) ht R S a a'
  refine ⟨raised R a (bias t) (X ∘ f) (clocks t),raised S a' (bias t) (Y ∘ f) (clocks t),
    tapered θ (w ∘ f),shiftCubic R a (bias t) F,shiftQuadratic S a' (bias t) H,
    ⟨hm.one,hR,hS,raised_clock R a (X ∘ f) t,hm.first,hm.second,hm.stable⟩,
    raised_clock S a' (Y ∘ f) t,?_⟩
  exact (shifted_signal R S a a' (bias t) F H (X ∘ f) (Y ∘ f) (clocks t) θ (w ∘ f)).symm

#print axioms based_pull

end Cyclic.Orders.Joint.Rebase
end
