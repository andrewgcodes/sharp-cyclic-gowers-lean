import OrdersCrossingCommonGenerators

/-! Masking freezes some coordinates and translates
the rest. The clock is translated before the inverse
harmonic is applied, so it has only two possible slopes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
open NearFour.Exact (InBox)
open Cyclic.Orders.Flag (box_neg box_sub box_mono)
variable {p r e L H T N : ℕ} {U : Fin e → ZMod p}
variable {x y a b z : ZMod p}
open Cyclic.Orders.NearFour.Sweep (site)
variable {v w : X p (r+2)} {d : Draw p} {q : ZMod p}
variable {m J : ℕ} {s : History p}
open Cyclic.Orders.Flag (Word)
open Cyclic.Orders.Flag.Removal (masked)
variable {c : X p (r+1)}


lemma LinesIn.mask (h : LinesIn U L x y v w) (hc : ∀ i, c i ∈ Set.range U)
    (u : Word (r+1)) :
    LinesIn U (L+1) x y (masked c (Fin.tail v) u) (masked c (Fin.tail w) u) := by
  intro i
  by_cases hi : i ∈ u
  · simp [masked,hi]
    exact (h i.succ).translate (listed (hc i))
  simpa [masked,hi] using
    (Along.fixed (x:=x) (y:=y) (L:=L+1) (listed (hc i)))

def endpointArg (z : ZMod p) (v : X p (r+2)) (b : Bool) :=
  if b then z+v 0 else z

lemma LinesIn.endpoint (h : LinesIn U L x y v w) (hz : z ∈ Set.range U) (b : Bool) :
    Along U (L+1) x y (endpointArg z v b) (endpointArg z w b) := by
  cases b
  · exact Along.fixed (listed hz)
  exact (h 0).translate (listed hz)

variable [Fact (Nat.Prime p)]

def ArrayBound {I : Type} (V : I → X p (r+1) → ZMod p → ℂ) (j : ℕ)
    (U : Fin e → ZMod p) (L : ℕ) (x y : ZMod p) (ρ R : ℝ) :=
  ∀ (u u' : X p (r+1)) (t t' : ZMod p), LinesIn U L x y u u' →
    Along U L x y t t' → ∀ i, ρ * ‖V i u ((j:ZMod p)⁻¹*t) - V i u' ((j:ZMod p)⁻¹*t')‖ ≤ R

theorem ArrayBound.vertex {I : Type} {V : I → X p (r+1) → ZMod p → ℂ} {j : ℕ}
    {ρ R : ℝ} (h : ArrayBound V j U (L+1) x y ρ R)
    (hc : ∀ i, c i ∈ Set.range U) (hz : z ∈ Set.range U) (hv : LinesIn U L x y v w)
    (i : Word (r+1) × I × Bool) :
    ρ * ‖vertexTable V j z c v i - vertexTable V j z c w i‖ ≤ R :=
  h _ _ _ _ (hv.mask hc i.1) (hv.endpoint hz i.2.2) i.2.1

#print axioms LinesIn.mask
#print axioms LinesIn.endpoint
#print axioms ArrayBound.vertex

end Cyclic.Orders.Joint.Crossing
end
