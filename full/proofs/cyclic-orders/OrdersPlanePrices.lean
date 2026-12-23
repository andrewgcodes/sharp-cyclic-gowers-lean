import OrdersPlaneTriple

/-! Every cost of an enlarged stage remains bounded by the
corresponding unit-scale cost times H. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response.Return.Anchored.Plan
open Sharp (eps)
open Cyclic.Orders.Joint.Scale (remaining AffineAt)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {B H u v N K t b : ℕ}
open Cyclic.Orders.Joint.Scale

def affordable (H x y : ℕ) := x ≤ y*H

lemma same (hH : 1 ≤ H) (a : ℕ) : affordable H a a := Nat.le_mul_of_pos_right _ hH

namespace affordable
variable {x y x' y' : ℕ}

lemma plus (hx : affordable H x x') (hy : affordable H y y') :
    affordable H (x+y) (x'+y') := by
  unfold affordable at *
  rw [add_mul]
  exact Nat.add_le_add hx hy

lemma left (a : ℕ) (hx : affordable H x x') : affordable H (a*x) (a*x') := by
  unfold affordable at *
  rw [mul_assoc]
  exact Nat.mul_le_mul_left a hx

lemma right (a : ℕ) (hx : affordable H x x') : affordable H (x*a) (x'*a) := by
  rw [mul_comm x,mul_comm x']
  exact left a hx

end affordable

structure Under (A : Stage H (u*H)) (D : Stage 1 (u*1)) : Prop where
  positive : 1 ≤ H
  origin : affordable H (u*H) (u*1)
  P : affordable H A.P D.P
  N : affordable H A.N D.N
  s : affordable H A.s D.s
  b₁ : affordable H A.b₁ D.b₁
  b₂ : affordable H A.b₂ D.b₂
  input : affordable H (cost₁ A.N (u*H) A.s) (cost₁ D.N (u*1) D.s)

theorem stage_under (B u v : ℕ) (hH : 1 ≤ H) :
    Under (stage B u v H hH) (unitStage B u v) := by
  obtain ⟨h,h₁,h₂⟩ := pass_size B u v hH
  refine ⟨hH,?_,?_,?_,?_,h₁,h₂,?_⟩
  · exact (congrArg (· * H) (Nat.mul_one u)).symm.le
  · exact (congrArg (· * H) (Nat.mul_one (rates u v).P)).symm.le
  · exact (congrArg (· * H) (Nat.mul_one (rates u v).N)).symm.le
  · exact (congrArg (· * H) (Nat.mul_one (rates u v).s)).symm.le
  exact h

end Cyclic.Orders.Joint.Response.Return.Anchored.Plan
end
