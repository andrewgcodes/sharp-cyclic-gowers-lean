import OrdersShearMultiply

/-! The actual arguments on the prime block include a
translation of the cubic input. Keep its offset and prove
the congruence for every natural lift of the index. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Gowers
variable {s : ℕ} {B : ℝ} {a b : ℂ} {X Y : Vec r} {U V : Vec s}
open NearFour (AffineLift)
variable {N : ℕ} {u : ZMod N → Vec r} {v : ZMod N → Vec s}
open NearFour.Exact (Stable)
open scoped ComplexConjugate
variable {w : ZMod N → ℂ} {m l : ℕ}


def AffineClass (u : ZMod N → Vec r) :=
  ∃ a R : Vec r, ∀ j : ℕ, Nil.integral (a + j • R - u j)

theorem shifted_class (hu : AffineLift u) (a : ZMod N) :
    AffineClass (fun j => u (a+j)) := by
  refine ⟨u a,u 1,fun j => ?_⟩
  have h := (hu a (j : ZMod N)).sub (Nil.integral_zero.sub (multiple_grid hu j))
  convert h using 1
  abel

lemma based_class (hu : AffineLift u) : AffineClass u :=
  ⟨0,u 1,fun j => by rw [zero_add]; exact multiple_grid hu j⟩

structure GuardedPair (B : ℝ) (u : ZMod N → Vec r) (v : ZMod N → Vec s)
    (w : ZMod N → ℂ) : Prop where
  one : 1 ≤ B
  left : AffineClass u
  right : AffineClass v
  left_bound : ∀ x, ‖u x‖ ≤ B
  right_bound : ∀ x, ‖v x‖ ≤ B
  stable : ∀ x y, PairGuard B (u x) (u y) (v x) (v y) (w x) (w y)

lemma GuardedPair.conjugate (h : GuardedPair B u v w) :
    GuardedPair B u v (fun x => conj (w x)) :=
  ⟨h.one,h.left,h.right,h.left_bound,h.right_bound,fun x y => (h.stable x y).conjugate⟩

theorem affine_pair (hB : 1 ≤ B) {g : ZMod N → ℂ}
    (hf : Stable B u w) (hg : Stable B v g) (a : ZMod N) (φ : ZMod N →+ ZMod N) :
    GuardedPair (2*B) (fun x => u (a+x)) (fun x => v (φ x))
      (fun x => conj (w (a+x))*g (φ x)) :=
  ⟨by linarith,shifted_class hf.1 a,based_class (hg.1.comp φ),
    fun _ => (hf.2.1 _).trans (by linarith),fun _ => (hg.2.1 _).trans (by linarith),
    fun x y => multiply_guards (by linarith : 0 ≤ B) hf hg (a+x) (a+y) (φ x) (φ y)⟩

#print axioms shifted_class
#print axioms based_class
#print axioms GuardedPair.conjugate
#print axioms affine_pair

end Cyclic.Orders.Joint.Shear
end
