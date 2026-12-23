import OrdersPreserveShift

/-! Record the specific slope being subtracted. Its
dependence on the companion pair is fixed on later subsets. -/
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

variable {B : ZMod p × ZMod p → Coeff r →+ G}
    {b : ZMod p × ZMod p → Coeff r → G}

def Given (π : Vec d →+ G) (m : ℕ) (D : Point (ZMod p) → Prop)
    (A : Data n K C Z) (g : Point (ZMod p) → G) (i : Fin 3)
    (B : ZMod p × ZMod p → Coeff r →+ G) (b : ZMod p × ZMod p → Coeff r → G) :=
  ∀ z, D z → Close π (2^m) (g z -
    (B (companion i z) (A.fine (entry i z)) + b (companion i z) (A.coarse (entry i z))))

def other (T : Frame p i j l) {K : Type} (B : ZMod p × ZMod p → K)
    (z s : ZMod p) := B (companion i (T.path z 0 s))

def removeSlope (A : Data n K C Z) (g : Point (ZMod p) → G)
    (i : Fin 3) (B : ZMod p × ZMod p → Coeff r →+ G) (z : Point (ZMod p)) :=
  g z - B (companion i z) (A.fine (entry i z))

theorem along (h : Given π m D A g i B b) :
    ∀ z, Row π m (T.slice D z) (slice T g z) A.fine A.coarse (other T B z) (other T b z) := by
  intro z s t ht
  have hu := h (T.path z t s) ht
  rw [(T.panel z).within_i,← locate,(T.panel z).first] at hu
  exact hu

theorem drop_eq (g : Point (ZMod p) → G)
    (B : ZMod p × ZMod p → Coeff r →+ G) (q : ℕ) (z : ZMod p) :
    slice T (fun x => q • removeSlope A g i B x) z =
      fun s t => q • remove (slice T g z) (other T B z) A.fine s t := by
  funext s t
  simp only [slice,removeSlope,remove,other,(T.panel z).within_i t s,← locate,(T.panel z).first]

theorem fixed_after (h : Given π m D A g i B b) :
    Fixed π (m+1) D A.coarse (removeSlope A g i B) i := by
  intro x y hx hy hc he
  have hh := Rectify.sub (h _ hx) (h _ hy)
  rw [hc,he] at hh
  rw [removeSlope,removeSlope,hc,pow_succ,mul_two]
  convert hh using 1
  abel

#print axioms along
#print axioms drop_eq
#print axioms fixed_after
end Cyclic.Orders.Joint.Preserve
end
