import OrdersShearAffine

/-! Express the two signs in the phase itself. The
linear coefficient maps are allowed unrestricted height,
so both signs are absorbed before taking any approximation. -/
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


def oppositeCubic (F : CubicForm r) : CubicForm r :=
  F.comp ((-1:ℝ) • (LinearMap.id : Vec r →ₗ[ℝ] Vec r))

lemma opposite_apply (F : CubicForm r) (x y z : Vec r) :
    oppositeCubic F x y z = -(F x y z) := by
  change F ((-1:ℝ) • x) y z = _
  rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,neg_one_mul]

lemma value_conj (F : CubicForm r) (H : QuadraticForm s)
    (u : ZMod N → Vec r) (v : ZMod N → Vec s) (w : ZMod N → ℂ) (x : ZMod N) :
    conj (value F H u v w x) =
      value (oppositeCubic F) (-H) u v (fun y => conj (w y)) x := by
  simp only [value,map_mul,← Gowers.e_neg,opposite_apply,LinearMap.neg_apply,neg_add]

lemma value_product (F : CubicForm r) (H : QuadraticForm s)
    (u : ZMod N → Vec r) (v : ZMod N → Vec s)
    (w g : ZMod N → ℂ) (a : ZMod N) (φ : ZMod N →+ ZMod N) (x : ZMod N) :
    conj (w (a+x)*e (F (u (a+x)) (u (a+x)) (u (a+x)))) *
      (g (φ x)*e (H (v (φ x)) (v (φ x)))) =
    value (oppositeCubic F) H (fun z => u (a+z)) (fun z => v (φ z))
      (fun z => conj (w (a+z))*g (φ z)) x := by
  simp only [value,map_mul,opposite_apply,NearFour.phase_sum,Gowers.e_neg]
  ring

def AffineTest (m l : ℕ) {N : ℕ} (f : ZMod N → ℂ) : Prop :=
  ∃ r ≤ l, ∃ s ≤ m, ∃ (u : ZMod N → Vec r) (v : ZMod N → Vec s) (w : ZMod N → ℂ)
    (F : CubicForm r) (H : QuadraticForm s),
    GuardedPair (2*(2:ℝ)^l) u v w ∧ ∀ x, f x = value F H u v w x

lemma AffineTest.conjugate {f : ZMod N → ℂ} (h : AffineTest m l f) :
    AffineTest m l (fun x => conj (f x)) := by
  obtain ⟨r,hr,s,hs,u,v,w,F,H,hg,he⟩ := h
  refine ⟨r,hr,s,hs,u,v,fun x => conj (w x),oppositeCubic F,-H,hg.conjugate,?_⟩
  intro x
  exact (congrArg (starRingEnd ℂ) (he x)).trans (value_conj F H u v w x)

#print axioms opposite_apply
#print axioms value_conj
#print axioms value_product
#print axioms AffineTest.conjugate

end Cyclic.Orders.Joint.Shear
end
