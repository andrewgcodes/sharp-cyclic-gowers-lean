import OrdersDescentQualitativeDefs
import SharpBalanceMenu

/-! Changing the recorded filtration length leaves the coordinates, the
integer lattice, and all sampled values unchanged. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance.Legacy
open scoped Classical
set_option autoImplicit false
variable {d s p : ℕ} (G : Coord.Model d) (hw : ∀ i, G.w i ≤ s-1)

def model : Model d where
  step := s-1
  w := G.w
  positive := G.positive
  degree := hw
  sorted := G.sorted
  mul := G.mul
  assoc := G.assoc
  ordered := G.ordered
  law := G.law
  mul_integral := G.mul_integral

lemma equiv {x y : Vec d} : (model G hw).EquivMod x y ↔ G.EquivMod x y := by
  rw [Model.equiv_iff,Coord.Model.equiv_iff]
  rfl

def forget : (model G hw).Space → G.Space :=
  Quotient.lift (fun x : (model G hw).Point => G.project x)
    (fun _ _ h => G.project_eq.mpr ((equiv G hw).mp (QuotientGroup.leftRel_apply.mp h)))

lemma continuous_forget : Continuous (forget G hw) :=
  (QuotientGroup.isQuotientMap_mk (model G hw).lattice).continuous_iff.mpr
    G.project_continuous

def entry (F : Sharp.Regular.Readout G) (h : ∀ x, ‖F x‖ ≤ 1) : Entry s :=
  ⟨d,model G hw,rfl,⟨fun x => F (forget G hw x),F.continuous.comp (continuous_forget G hw)⟩,
    fun x => h (forget G hw x)⟩

def cycle (g : Sharp.Balance.Cycle G p) : Cycle (model G hw) p :=
  ⟨g.path,g.curve,g.zero,fun x y h => (equiv G hw).mpr (g.periodic x y h)⟩

lemma term [NeZero p] (F : Sharp.Regular.Readout G) (h : ∀ x, ‖F x‖ ≤ 1)
    (g : Sharp.Balance.Cycle G p) (x : ZMod p) :
    (entry G hw F h).term (cycle G hw g) x = F (G.project (g.rep x)) := rfl

#print axioms term
end Cyclic.Orders.Nil.Balance.Legacy
end
