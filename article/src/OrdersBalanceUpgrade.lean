import OrdersBalanceMenu
import SharpLinkApprox
import SharpPartnersDropDefs

/-! An update by a fixed scalar multiple of a second observable lives
on an ordered product. Clipping restores the unit-disk constraint. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset
open Coord (clip norm_clip)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {s : ℕ}
namespace Entry
variable (A B : Entry s) (a : ℂ)

def both : Bool → Entry s
  | false => A
  | true => B

def upgrade : Entry s where
  dim := Interleaved.dim (fun i => (both A B i).dim)
  model := joint (both A B)
  step := joint_step _
  readout :=
    ⟨fun x => clip (component (both A B) false x + a * component (both A B) true x),
    Sharp.Assembly.clip_continuous.comp ((component _ _).continuous.add
      (continuous_const.mul (component _ _).continuous))⟩
  unit _ := norm_clip _

variable {p : ℕ}

def update (g : Cycle A.model p) (h : Cycle B.model p) : Cycle (upgrade A B a).model p :=
  combine (both A B) (fun b => match b with
    | false => g
    | true => h)

lemma updated [NeZero p] (g : Cycle A.model p) (h : Cycle B.model p) :
    (upgrade A B a).term (update A B a g h) =
      fun x => clip (A.term g x + a * B.term h x) := by
  let M := both A B
  let u : ∀ i, Cycle (M i).model p := fun b => match b with
    | false => g
    | true => h
  funext x
  change clip (component M false ((joint M).project ((combine M u).rep x)) +
    a * component M true ((joint M).project ((combine M u).rep x))) = _
  rw [component_term,component_term]
  rfl

def adapt {d : ℕ} (H : Model d) (hs : H.step = s-1) (q : H.Space → A.model.Space) (hq : Continuous q) : Entry s :=
  ⟨d,H,hs,⟨fun y => A.readout (q y), A.readout.continuous.comp hq⟩,fun _ => A.unit _⟩

lemma eval_adapt [NeZero p] {d : ℕ} (H : Model d) (hs : H.step = s-1) (q : H.Space → A.model.Space)
    (hq : Continuous q) (g : Cycle A.model p) (u : Cycle H p)
    (h : ∀ n, A.model.project (g.path n) = q (H.project (u.path n))) :
    A.term g = (A.adapt H hs q hq).term u := by
  funext x
  exact congrArg A.readout (h x.val)

end Entry

/-- A realized test uses a model from a fixed list chosen before the prime. -/
def Win {p : ℕ} [NeZero p] (S : Finset Transfer.Source) (f : ZMod p → ℂ) (η : ℝ) :=
  ∃ s ∈ S, ∃ u : ZMod p → Vec s.d, s.G.Polynomial u ∧
    η ≤ ‖𝔼 x, f x * conj (s.F (u x))‖

def Improve {p : ℕ} [NeZero p] (R : Finset (Entry s)) (f approx : ZMod p → ℂ) (η : ℝ) :=
  ∃ B ∈ R, ∃ u : Cycle B.model p, η ≤ ‖Regular.correlation (f-approx) (B.term u)‖

def Covered (s : ℕ) (S : Finset Transfer.Source) (D : ℕ) := ∀ t ∈ S, t.Good s D

variable {p : ℕ} [NeZero p] {f approx : ZMod p → ℂ} {η : ℝ}

lemma Win.mono {S S' : Finset Transfer.Source} (h : Win S f η) (hS : S ⊆ S') :
    Win S' f η := by
  obtain ⟨a,ha,u,hu,hc⟩ := h
  exact ⟨a,hS ha,u,hu,hc⟩

lemma Improve.mono {R R' : Finset (Entry s)} (h : Improve R f approx η) (hR : R ⊆ R') :
    Improve R' f approx η := by
  obtain ⟨a,ha,u,hc⟩ := h
  exact ⟨a,hR ha,u,hc⟩

#print axioms Entry.updated
end Cyclic.Orders.Nil.Balance
end
