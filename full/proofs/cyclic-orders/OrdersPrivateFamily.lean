import OrdersPrivateEither

/-! A private chart is indexed by the fixed numerical label.
Empty planes may be assigned the zero-dimensional chart. This
makes the family independent of all future samples. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
variable {p n m r s d : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

structure LocalPlane (n m : ℕ) (A : ZMod p × ZMod p → Prop)
    (q : ZMod p → ZMod p → V) where
  r : ℕ
  s : ℕ
  d : ℕ
  plane : Menu.Plane p r s d n A q
  width : d ≤ m

lemma trivial_lift (n p : ℕ) : Lifts n (fun _ : ZMod p => (0 : Vec 0)) := by
  refine ⟨Nat.zero_le _,fun _ i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
  intro _
  exact le_trans (Finset.card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)) Nat.one_le_two_pow

theorem local_plane {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}
    (h : (∃ z, A z) → ∃ j ≤ n, ∃ l ≤ m, Chart j l A q) :
    Nonempty (LocalPlane n m A q) := by
  by_cases ha : ∃ z, A z
  · obtain ⟨M⟩ := measure_chart (h ha)
    exact ⟨⟨M.r,M.s,M.d,M.plane,M.width⟩⟩
  have H (x y) (hxy : A (x,y)) : False := ha ⟨_,hxy⟩
  exact ⟨⟨0,0,0,⟨fun _ => 0,fun _ => 0,Fin.elim0,⟨0,0,0,0⟩,Fin.elim0,
    fun _ _ => 0,trivial_lift _ _,trivial_lift _ _,fun x y e => (H x y e).elim,
    fun x y e => (H x y e).elim,fun x y e => (H x y e).elim⟩,Nat.zero_le _⟩⟩

variable {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V}

abbrev Family (n m : ℕ) (D : Point (ZMod p) → Prop) (F : Point (ZMod p) → V) :=
  ∀ a, LocalPlane n m (fun z => D (a,z)) (fun x y => F (a,x,y))

lemma choose_family (h : ∃ j ≤ n, ∃ l ≤ m, Plane j l D F) :
    Nonempty (Family n m D F) := by
  obtain ⟨j,hj,l,hl,h⟩ := h
  exact ⟨fun a => Classical.choice (local_plane (fun e => ⟨j,hj,l,hl,h a e⟩))⟩

structure Private (n m : ℕ) (D : Point (ZMod p) → Prop) (F : Point (ZMod p) → V) where
  first : Family n m D F
  second : Family n m (forward D) (forward F)
  third : Family n m (forward (forward D)) (forward (forward F))

theorem Prepared.families (h : Prepared n m D F) : Nonempty (Private n m D F) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := h
  exact ⟨⟨Classical.choice (choose_family h₁),Classical.choice (choose_family h₂),
    Classical.choice (choose_family h₃)⟩⟩

#print axioms Prepared.families
end Cyclic.Orders.Joint.Response
end
