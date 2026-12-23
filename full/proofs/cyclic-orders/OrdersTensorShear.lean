import OrdersTensorBound

/-! Read the two components of a sheet with their
original signs. Apply the integral shear to the entire
mixed array only once. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Reclose (lifted combined model)
variable {S}


variable (S) in
def Sheet.mixedReal : Vec S.width →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ (Vec S.q)).comp S.cross

variable (S) in
def Sheet.mixedTop : Vec S.width →ₗ[ℝ] Vec S.q :=
  S.oldMap.comp S.prev - (LinearMap.snd ℝ ℝ (Vec S.q)).comp S.cross

variable (S) in
def Sheet.bare (x : Point (ZMod p)) := -(S.pure x).2

variable (S) in
def Sheet.table (x : Point (ZMod p)) := ev S.V (S.word x)

variable (S) in
def Sheet.target (F : Point (ZMod p) → ℝ) (x : Point (ZMod p)) :=
  S.D • F x - (S.pure x).1

variable (S) in
def Sheet.fullMap := combined S.mixedTop S.mixedReal (read S.B)

lemma Sheet.Exact.split (h : S.Exact D F n) {x : Point (ZMod p)} (hx : D x) :
    ∃ v : Vec S.q, ‖v‖ ≤ 2^n ∧
      S.mixedReal (S.mixedInput x) + read S.B v + S.table x = S.target F x ∧
      integral (v - (S.bare x + S.mixedTop (S.mixedInput x))) := by
  obtain ⟨v,hv,he,hi⟩ := h _ hx
  rw [S.response_eval] at he hi
  refine ⟨v,hv,?_,?_⟩
  · change (S.cross (S.mixedInput x)).1 + read S.B v + ev S.V (S.word x) =
      S.D • F x - (S.pure x).1
    rw [he,Prod.fst_add]
    abel
  · change integral (v - (-(S.pure x).2 +
      (S.oldMap (S.prev (S.mixedInput x)) - (S.cross (S.mixedInput x)).2)))
    rw [S.initial_eval]
    rw [Prod.snd_add] at hi
    convert hi using 1
    abel

#print axioms Sheet.Exact.split

end Cyclic.Orders.Joint.Response
end
