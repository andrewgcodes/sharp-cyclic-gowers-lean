import OrdersTetWord

/-! A separate zero sum is enough for the tensor condition
when the other argument is fixed. The same quadruple controls
the measured columns and the original output. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Menu (eval cost)
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Alternating
variable {p d m n : ℕ} {V : Type} [AddCommGroup V]
  {D : ZMod p → Prop} {u : Point (ZMod p)}


open Denom.Exact (ev)

variable {r s : ℕ} [Module ℝ V] {P : ZMod p × ZMod p → Prop}
  {f : ZMod p → ZMod p → V} (M : Menu.Plane p r s d n P f)

theorem along_left (x : ZMod p)
    (h : Quad (fun t => P (t,x)) u) (hz : alt4 M.Z u = 0) :
    ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^(2+n)) ∧
      (∀ i, (z i:ℝ) = alt4 (fun t => M.E t x) u i) ∧
      ev M.U z = alt4 (fun t => f t x) u := by
  have he : (word u).value M.Z = 0 := (value u M.Z).trans hz
  obtain ⟨z,hz',hl,hu⟩ := Activation.evaluate_lifts M
    (fun i => ((word u).ends i,x)) (word u).weights (length u)
    (fun i _ => supported h i) (Align.first (word u) he (M.Y x))
  exact ⟨z,hz',fun i => (hl i).trans (congrFun (slots u (fun t => M.E t x)) i),
    hu.symm.trans (slots u (fun t => f t x))⟩

theorem along_right (x : ZMod p)
    (h : Quad (fun t => P (x,t)) u) (hz : alt4 M.Y u = 0) :
    ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^(2+n)) ∧
      (∀ i, (z i:ℝ) = alt4 (M.E x) u i) ∧
      ev M.U z = alt4 (f x) u := by
  have he : (word u).value M.Y = 0 := (value u M.Y).trans hz
  obtain ⟨z,hz',hl,hu⟩ := Activation.evaluate_lifts M
    (fun i => (x,(word u).ends i)) (word u).weights (length u)
    (fun i _ => supported h i) (Align.second (word u) he (M.Z x))
  exact ⟨z,hz',fun i => (hl i).trans (congrFun (slots u (M.E x)) i),
    hu.symm.trans (slots u (f x))⟩

#print axioms along_left
#print axioms along_right
end Alternating
end Cyclic.Orders.Joint.Response
end
