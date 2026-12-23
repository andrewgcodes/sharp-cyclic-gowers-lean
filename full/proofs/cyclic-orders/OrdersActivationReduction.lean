import OrdersActivationReturn
import OrdersResponsePairs

/-! Scalarize the finite table together with all chosen
generators. The inverse is only additive. It is applied after
subtracting the real polynomial residues, so all remaining
multipliers of the readout are integral. -/
noncomputable section
namespace Cyclic.Orders.Joint.Activation
open Finset
open Menu (eval cost)
open Denom.Exact (IBox ev)
open NearFour.Exact (sums sums_iff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X V G I J : Type} [AddCommGroup V] [AddCommGroup G]
  {k b n d m : ℕ}
open NearFour (Vec Lifts BiAffine)
open Cyclic.Orders.Joint.Response (Form)
variable [Module ℝ V] {p r s : ℕ}

structure Retraction (f : ZMod p → ZMod p → V) (U : Fin d → V) where
  encode : V →+ ℝ
  restore : ℝ →+ V
  table : ∀ a x, restore (encode (f a x)) = f a x
  columns : ∀ i, restore (encode (U i)) = U i

lemma retraction [NeZero p] (f : ZMod p → ZMod p → V) (U : Fin d → V) :
    Nonempty (Retraction f U) := by
  obtain ⟨a,b,h⟩ := Response.scalarize (Sum.elim (Function.uncurry f) U)
  exact ⟨⟨a,b,fun x y => h (.inl (x,y)),fun i => h (.inr i)⟩⟩

namespace Retraction
variable {f : ZMod p → ZMod p → V} {U : Fin d → V} (A : Retraction f U)

def scalar (a x : ZMod p) := A.encode (f a x)

def coeff := A.encode ∘ U

omit [Module ℝ V] in
theorem separate {D : ZMod p × ZMod p → Prop} (hf : NearFour.Separate D f) :
    NearFour.Separate D A.scalar := by
  constructor
  · intro a x y z t hx hy hz ht he
    rw [scalar,scalar,scalar,scalar,← map_add,← map_add,hf.1 _ _ _ _ _ hx hy hz ht he]
  intro a x y z t hx hy hz ht he
  change A.encode (f x a) + A.encode (f y a) = A.encode (f z a) + A.encode (f t a)
  rw [← map_add,← map_add,hf.2 _ _ _ _ _ hx hy hz ht he]

omit [Module ℝ V] in
theorem word [Fintype I] {c : ℕ} (q : I → V) (u : I → ℤ)
    (h : IBox n U (c • eval q u)) :
    IBox n A.coeff (c • eval (A.encode ∘ q) u) := by
  have H := Response.words A.encode h
  rw [map_nsmul,← Menu.eval_map] at H
  exact H

theorem decode [NeZero p] {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
    (hZ : Lifts k Z) (hY : Lifts m Y) (P : BiAffine r s) (Q : Fin d → BiAffine r s)
    (a x : ZMod p) (e : Vec d) (c : ℕ) (j : ℝ)
    (he : ∀ i, ∃ z : ℤ, e i - (Q i).eval (Z a) (Y x) = z)
    (h : c • A.scalar a x = P.eval (Z a) (Y x) + (∑ i, A.coeff i * e i) + j) :
    c • f a x = (Response.restored A.restore A.coeff P Q).eval (Z a) (Y x) +
        (∑ i, e i • U i) + A.restore j := by
  have H := congrArg A.restore h
  rw [map_nsmul,scalar,A.table,map_add,
    Response.restored_eval _ _ _ _ (Response.on_grid hZ a) (Response.on_grid hY x) he] at H
  simpa only [coeff,Function.comp_apply,A.columns] using H

#print axioms separate
#print axioms decode
end Retraction
end Cyclic.Orders.Joint.Activation
end
