import OrdersCornerWordRead

/-! One real scalar per coarse label. The same generator
list controls all popular fourth differences on the full product
of three cyclic groups. -/
noncomputable section
namespace Cyclic.Orders.Joint.Corners
open Finset
open Coefficients.Grid (grid Product)
open Cube (pr)
open Menu (eval cost)
open NearFour.Metric (Close)
open Denom.Exact (ev IBox)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k d m n : ℕ} {I H V E : Type}
  [AddCommGroup H] [AddCommGroup V] [NormedAddCommGroup E]



open NearFour (Vec)
open NearFour.Slope (read Gap)
open Joint.Drift (step real Space project)
variable {r a b L : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)}

open Response (toSteps Point)
open Response.Return.Anchored.Plan.Packet (point)
open NearFour.Slope (alt4 Quad)
variable {p : ℕ} [NeZero p]

def size (a b L n m : ℕ) := digits 4 a b L (fee 3+n) (fee 3+m)

def words (k n : ℕ) (P : Fin d → ℝ) (A : Triple p → Prop) (f : Triple p → ℝ) : Prop :=
  eps k ≤ pr (fun x : Params 4 (Triple p) => inside A x ∧ IBox n P (alt (fun w => f (slot w x))))

theorem exact_four (hg : Gap U W (2^L)) (hr : r ≤ 2^b) (hd : d ≤ 2^a)
    {P : Fin d → Space U W}
    {A : Point (ZMod p) → Prop} {f : Point (ZMod p) → Space U W}
    (hp : eps k ≤ pr A)
    (h : ∀ i x y q, Quad (A ∘ point i x y) q → Near (step U W) P n m (alt4 (f ∘ point i x y) q)) :
    words (k*4096) (size a b L n m) (Fin.append (scalar ∘ P) U)
      (A ∘ (toSteps p).symm) (scalar ∘ f ∘ (toSteps p).symm) := by
  apply (four hp h).trans
  refine Cube.pr_mono fun x hx => ⟨hx.1,?_⟩
  exact read_alt hg hr hd (fun w => f ((toSteps p).symm (slot w x))) hx.2

#print axioms exact_four
end Cyclic.Orders.Joint.Corners
end
