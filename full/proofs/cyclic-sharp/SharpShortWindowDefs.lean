import SharpObstructionDefs
import SharpCoordChar

/-! A cyclic positive-definite window and the associated cube criterion. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Finset Coord
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [NeZero p]

def WindowStatement : Prop :=
  ∀ {p r : ℕ} [NeZero p], Odd p → ∀ a : Vec r, Coord.integral ((p : ℝ) • a) →
    ∀ f : ZMod p → ℂ, (∀ (h : Fin 4 → ZMod p) (x : ZMod p),
      (∀ w : Vertex 4, ∀ i : Fin r, |centered (((Gowers.vertex h x w).val:ℝ) • a) i| < 1/4) →
      Gowers.cube (fun _ : Vertex 4 => f) h x = 1) → (1/4:ℝ)^r ≤ Gowers.U 4 f

namespace Window

def I (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter fun x => x.val ≤ p/4

def cut (x : ZMod p) : ℝ := if x ∈ I p then 1 else 0

def density (p : ℕ) [NeZero p] : ℝ := 𝔼 x : ZMod p, cut x

def w (t : ZMod p) : ℝ := (𝔼 x : ZMod p, cut x * cut (x+t)) / density p

def coeff (k : ZMod p) : ℝ := ‖Gowers.hat (fun x => (cut x : ℂ)) k‖^2 / density p

def W (x : Grid p r) : ℝ := ∏ i, w (x i)
def weight (k : Grid p r) : ℝ := ∏ i, coeff (k i)

end Window
end Cyclic.Sharp.Obstruction
end
