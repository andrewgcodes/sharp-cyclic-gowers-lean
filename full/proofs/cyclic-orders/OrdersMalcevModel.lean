import OrdersCoordMalcevBasic

/-! Reconstruction from an ordered chart once its weighted degree
has been established. The isomorphism is the original chart. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Frame
open scoped commutatorElement
set_option autoImplicit false
variable {H : Type} [Group H] {d : ℕ} (P : Frame d H)

@[simp] lemma chart_op (x y : Vec d) : P.chart (P.op x y) = P.chart x * P.chart y :=
  P.chart.apply_symm_apply _

lemma op_integer {x y : Vec d} (hx : integral x) (hy : integral y) :
    integral (P.op x y) := by
  rw [← P.integer,chart_op]
  exact P.lattice.mul_mem ((P.integer _).mpr hx) ((P.integer _).mpr hy)

def model (h : P.Law) : Model d where
  step := P.step
  w := P.w
  positive := P.positive
  degree := P.degree
  sorted := P.sorted
  mul := P.op
  assoc x y z := P.chart.injective (by simp only [chart_op,mul_assoc])
  ordered := P.ordered_mul
  law := h
  mul_integral := P.op_integer

variable (h : P.Law)

def iso : (P.model h).Point ≃* H where
  toEquiv := (P.model h).ofVec.symm.trans P.chart
  map_mul' x y := P.chart_op x y

lemma iso_generator (i : Fin d) (t : ℝ) :
    P.iso h ((P.model h).generator i (Multiplicative.ofAdd t)) =
      P.axis i (Multiplicative.ofAdd t) :=
  P.single i t

lemma iso_lattice (x : (P.model h).Point) :
    P.iso h x ∈ P.lattice ↔ x ∈ (P.model h).lattice :=
  P.integer x

lemma iso_filtration (x : (P.model h).Point) (m : ℕ) :
    P.iso h x ∈ P.layer m ↔ x ∈ (P.model h).filtration m :=
  P.adapted x m

lemma iso_comm (i j : Fin d) :
    (P.model h).comm (Nil.axis i 1) (Nil.axis j 1) =
      P.chart.symm ⁅P.axis i (Multiplicative.ofAdd 1),P.axis j (Multiplicative.ofAdd 1)⁆ := by
  apply P.chart.injective
  rw [P.chart.apply_symm_apply]
  change P.iso h ((P.model h).ofVec ((P.model h).comm (Nil.axis i 1) (Nil.axis j 1))) = _
  rw [Model.comm_eq,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv]
  rw [← P.iso_generator h i,← P.iso_generator h j,commutatorElement_def]
  rfl

#print axioms model
#print axioms iso_generator
#print axioms iso_lattice
#print axioms iso_filtration
#print axioms iso_comm
end Cyclic.Orders.Nil.Malcev.Frame
end
