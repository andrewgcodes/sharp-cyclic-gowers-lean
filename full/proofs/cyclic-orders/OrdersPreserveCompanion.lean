import OrdersPreserveSlices

/-! After the fit on each plane, its fixed coordinate and
its row label must be determined by the same companion pair.
This remains true where the observed domain is sparse. -/
noncomputable section
namespace Cyclic.Orders.Joint.Preserve
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts StableGrid)
open NearFour.ShortGrid (Coeff)
open NearFour.Metric (Close)
open Joint.Scale (Row Coarse remove swapSet enlarge enlargeCost residualCost secondCost)
open Joint.Chart (Data)
open Joint.Chart.Data (laterBase)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m K C v w : ℕ} [NeZero p] {Z : ZMod p → Vec r}
    {G : Type} [AddCommGroup G] {π : Vec d →+ G} {L : ℝ}
    {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
    {F Y : ZMod p → Coeff r →+ G} {U V : ZMod p → Coeff r → G}
    (A : Data n K C Z) {frozen : Prop}

open Response (Point)
open Response.Return.Anchored.Plan.Packet (location point locate)
open Response.TripleSlope (entry companion Law)
open Response.Refine (Frame Good)
variable {i j l : Fin 3} {D : Point (ZMod p) → Prop} {g : Point (ZMod p) → G}
    (T : Frame p i j l)

def recover (i l : Fin 3) (u : ZMod p × ZMod p) :=
  entry l (point i u.1 u.2 0)

omit [NeZero p] in
lemma recover_other (hil : i ≠ l) (x : Point (ZMod p)) :
    recover i l (companion i x) = entry l x := by
  fin_cases i <;> fin_cases l <;> first | exact (hil rfl).elim | rfl

omit [NeZero p] in
theorem recover_row (z x y : ZMod p) :
    recover j i (companion j (T.path z x y)) = x ∧
    recover j l (companion j (T.path z x y)) = z := by
  rw [recover_other (T.panel z).distinct.1.symm,recover_other (T.panel z).distinct.2.1,
    ← locate,← locate,(T.panel z).first,(T.panel z).third]
  exact ⟨rfl,rfl⟩

def slice (T : Frame p i j l) (g : Point (ZMod p) → G) (z s t : ZMod p) :=
  g (T.path z t s)

def Fixed (π : Vec d →+ G) (m : ℕ) (D : Point (ZMod p) → Prop)
    (u : ZMod p → Coeff r) (g : Point (ZMod p) → G) (j : Fin 3) :=
  ∀ x y, D x → D y → companion j x = companion j y → u (entry j x) = u (entry j y) →
    Close π (2^m) (g x-g y)

def GoodAt (π : Vec d →+ G) (m : ℕ) (D : Point (ZMod p) → Prop)
    (A : Data n K C Z) (g : Point (ZMod p) → G) (j : Fin 3) (frozen : Prop) :=
  if frozen then Fixed π m D A.coarse g j else Response.TripleSlope.Law π m A.fine A.coarse g D j

#print axioms recover_row
end Cyclic.Orders.Joint.Preserve
end
