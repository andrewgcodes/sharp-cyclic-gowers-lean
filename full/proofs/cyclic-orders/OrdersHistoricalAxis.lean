import OrdersHistoricalClock

/-! Join the two old visible lists and one reference list. All
three are ordinary lifts. Only the reference equations require
support on the final projected domain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open NearFour.Three (clocked)
open NearFour.PairProof (join_lifts front back front_append back_append)
variable {V : Type} [AddCommGroup V] [Module ℝ V] {p r s n m k : ℕ}

structure Axis (p r s n : ℕ) (D : ZMod p → Prop) (Z : ZMod p → Vec r)
    (Y : ZMod p → Vec s) (f g : ZMod p → V) where
  d : ℕ
  X : ZMod p → Vec d
  lifts : Lifts n X
  left : Vec d →ₗ[ℝ] Vec r
  right : Vec d →ₗ[ℝ] Vec s
  recovers : ∀ a, left (X a) = Z a ∧ right (X a) = Y a
  zeros : ∀ {J : Type} [Fintype J] (x : J → ZMod p) (w : J → ℤ),
    (∀ j, w j ≠ 0 → D (x j)) → (∑ j, w j = 0) → Menu.eval (X ∘ x) w = 0 →
    Menu.eval x w = 0 ∧ Menu.eval (fun j => Menu.aug (Z (x j))) w = 0 ∧
      Menu.eval (fun j => Menu.aug (Y (x j))) w = 0 ∧
      Menu.eval (f ∘ x) w = 0 ∧ Menu.eval (g ∘ x) w = 0

def undo (r : ℕ) : Vec (r+1) →ₗ[ℝ] Vec r := LinearMap.pi fun i => LinearMap.proj i.succ

lemma undo_clock (Z : ZMod p → Vec r) (a : ZMod p) :
    undo r (clocked Z a) = Z a := by
  funext i
  change (Fin.cons (NearFour.Three.ticks a) (Z a) : Vec (r+1)) i.succ = _
  rw [Fin.cons_succ]

theorem assemble_axis [NeZero p] {D : ZMod p → Prop} {Z : ZMod p → Vec r}
    {Y : ZMod p → Vec s} {f g : ZMod p → V}
    (hz : Lifts n Z) (hy : Lifts m Y) (h : Readable k D (fun a => (f a,g a))) :
    Nonempty (Axis p r s (n+m+k+1) D Z Y f g) := by
  obtain ⟨l,U,hu,hf,hg⟩ := kills_pair h
  let W := fun a => Fin.append (Z a) (Y a)
  let H := fun a => Fin.append (W a) (U a)
  let R := (front (r+s) l).comp (undo (r+s+l))
  refine ⟨⟨r+s+l+1,clocked H,add_clock (join_lifts (join_lifts hz hy) hu),
    (front r s).comp R,(back r s).comp R,?_,?_⟩⟩
  · intro a
    simp only [R,LinearMap.comp_apply,undo_clock,H,front_append,W,back_append,and_self]
  intro J _ x w hx hw hX
  obtain ⟨he,he'⟩ := split_clock H x w hX
  obtain ⟨hW,hU⟩ := split_join W U x w he'
  obtain ⟨hZ,hY⟩ := split_join Z Y x w hW
  exact ⟨he,aug_zero Z x w hw hZ,aug_zero Y x w hw hY,hf x w hx hw hU,hg x w hx hw hU⟩

#print axioms assemble_axis
end Cyclic.Orders.Joint.Response
end
