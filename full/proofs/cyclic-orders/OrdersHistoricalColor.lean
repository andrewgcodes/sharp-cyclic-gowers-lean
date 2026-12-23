import OrdersHistoricalAxis

/-! Choose a single Freiman colour on each axis. No restriction
is placed on unused labels of the three lists. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact (freiman_color)
variable {p r s t n k l m : ℕ} [NeZero p]

theorem colors {D : Point (ZMod p) → Prop} {X : ZMod p → Vec r}
    {Y : ZMod p → Vec s} {Z : ZMod p → Vec t}
    (hD : eps n ≤ pr D) (hx : Lifts k X) (hy : Lifts l Y) (hz : Lifts m Z) :
    ∃ E, (∀ z, E z → D z) ∧ eps (n+(2*k+4)+(2*l+4)+(2*m+4)) ≤ pr E ∧
      Freiman (axisDom (Equiv.refl _) E) X ∧
      Freiman (axisDom (rot (ZMod p)).symm E) Y ∧ Freiman (axisDom (rot (ZMod p)) E) Z := by
  obtain ⟨f,hf⟩ := freiman_color hx
  obtain ⟨g,hg⟩ := freiman_color hy
  obtain ⟨h,hh⟩ := freiman_color hz
  obtain ⟨i,hi⟩ := Ordered.freeze_tag (j:=2*k+4) (fun z => f z.1) hD
  obtain ⟨j,hj⟩ := Ordered.freeze_tag (j:=2*l+4) (fun z => g z.2.1) hi
  obtain ⟨a,ha⟩ := Ordered.freeze_tag (j:=2*m+4) (fun z => h z.2.2) hj
  refine ⟨_,fun z e => e.2.2.2,ha,smaller (hf i) ?_,smaller (hg j) ?_,smaller (hh a) ?_⟩
  · rintro x ⟨y,hy⟩
    exact hy.2.2.1
  · rintro x ⟨y,hy⟩
    exact hy.2.1
  rintro x ⟨y,hy⟩
  exact hy.1

#print axioms colors
end Cyclic.Orders.Joint.Response
end
