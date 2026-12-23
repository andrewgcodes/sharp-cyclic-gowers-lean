import OrdersMarkTransverse

/-! Index the dense planes by the fixed coordinate and
the companion entry. These are genuine permutations of the
original domain, so all density comparisons use full averages. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts Freiman Realizes StableGrid)
open NearFour.Slope (alt4 Quad)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Refine
open TripleSlope (turn entry)
variable {p d n v : ℕ} [NeZero p] {X : ZMod p → Vec d} {D : Point (ZMod p) → Prop}


open Return.Anchored.Plan.Packet (point location Panel locate)
open TripleSlope (companion)
variable {i j l : Fin 3}

structure Frame (p : ℕ) (i j l : Fin 3) where
  path : ZMod p → ZMod p → ZMod p → Point (ZMod p)
  panel : ∀ z, Panel i j l z (path z)

omit [NeZero p] in
theorem frames (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    Nonempty (Frame p i j l) := by
  choose X hX using fun z : ZMod p => Return.Anchored.Plan.Packet.panels z hij hjl hil
  exact ⟨X,hX⟩

namespace Frame
variable (A : Frame p i j l)

def enter (z : Point (ZMod p)) := A.path z.1 z.2.2 z.2.1

omit [NeZero p] in
theorem injective : Function.Injective A.enter := by
  intro x y h
  have h₀ := congrArg (fun t => location t l) h
  have h₁ := congrArg (fun t => location t j) h
  have h₂ := congrArg (fun t => location t i) h
  simp only [enter,(A.panel x.1).third,(A.panel y.1).third] at h₀
  simp only [enter,(A.panel x.1).second,(A.panel y.1).second] at h₁
  simp only [enter,(A.panel x.1).first,(A.panel y.1).first] at h₂
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

def order := Equiv.ofBijective A.enter (Finite.injective_iff_bijective.mp A.injective)

def slice (D : Point (ZMod p) → Prop) (z : ZMod p) (y : ZMod p × ZMod p) :=
  D (A.path z y.2 y.1)

theorem measure (D : Point (ZMod p) → Prop) :
    pr (fun z : Point (ZMod p) => A.slice D z.1 z.2) = pr D :=
  Cube.pr_equiv A.order D

#print axioms measure
end Frame
end Refine
end Cyclic.Orders.Joint.Response
end
