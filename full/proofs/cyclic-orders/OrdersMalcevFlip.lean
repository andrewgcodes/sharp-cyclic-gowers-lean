import OrdersMalcevLaw
import OrdersApexMalcev

/-! Both signs for the commutator are allowed on an external chart.
Reversing the axes changes no cosets, paths, costs or degree conditions. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Frame
open scoped NNReal commutatorElement
set_option autoImplicit false
variable {H : Type} [Group H] {d : ℕ} (P : Frame d H)

def reversed : Frame d H where
  step := P.step
  w := P.w
  positive := P.positive
  degree := P.degree
  sorted := P.sorted
  layer := P.layer
  decreasing := P.decreasing
  comm := P.comm
  axis i := {
    toFun := fun z => P.axis i z⁻¹
    map_one' := by simp
    map_mul' := fun x y => by rw [mul_inv_rev,mul_comm,map_mul] }
  chart := (LinearEquiv.neg ℝ).toEquiv.trans P.chart
  ordered x := P.ordered (-x)
  adapted x n := by
    change P.chart (-x) ∈ P.layer n ↔ _
    simp only [P.adapted, Pi.neg_apply,neg_eq_zero]
  lattice := P.lattice
  integer x := (P.integer (-x)).trans (integral_neg_iff x)
  continuous := (P.continuous.comp (continuous_fst.neg.prodMk continuous_snd.neg)).neg

def LeftHeight (M : ℕ) : Prop :=
  ∀ i j k, |P.chart.symm ⁅P.axis i (Multiplicative.ofAdd 1),
    P.axis j (Multiplicative.ofAdd 1)⁆ k| ≤ M

def RightHeight (M : ℕ) : Prop :=
  ∀ i j k, |P.chart.symm (paperComm (P.axis i (Multiplicative.ofAdd 1))
    (P.axis j (Multiplicative.ofAdd 1))) k| ≤ M

lemma left_iff (M : ℕ) : P.LeftHeight M ↔ (P.model P.law).PresentationHeight M := by
  simp only [Model.PresentationHeight,iso_comm,LeftHeight]

lemma right_iff (M : ℕ) :
    P.RightHeight M ↔ (P.reversed.model P.reversed.law).PresentationHeight M := by
  rw [← P.reversed.left_iff]
  have h (i : Fin d) : P.reversed.axis i (Multiplicative.ofAdd 1) =
      (P.axis i (Multiplicative.ofAdd 1))⁻¹ := map_inv (P.axis i) _
  have he (x : H) : P.reversed.chart.symm x = -P.chart.symm x := rfl
  simp only [RightHeight,LeftHeight,h,he,commutatorElement_def,paperComm,
    inv_inv,Pi.neg_apply,abs_neg]

lemma reversed_lip {L : ℝ≥0} {F : H ⧸ P.lattice → ℂ} (h : P.PullLip L F) :
    P.reversed.PullLip L F := by
  have hc : Paper.chain P.reversed.lattice P.reversed.chart.symm =
      Paper.chain P.lattice P.chart.symm := Paper.chain_neg P.lattice P.chart.symm
  have hw : Paper.word P.reversed.lattice P.reversed.axis =
      Paper.word P.lattice P.axis := Paper.word_reparam P.lattice (fun _ _ => rfl)
  unfold PullLip
  rw [hc,hw]
  exact h

lemma reversed_poly {X I : Type} {T : Directions X I} {n : ℕ} {g : X → H}
    (h : T.Poly P n g) : T.Poly P.reversed n g := h

#print axioms left_iff
#print axioms right_iff
#print axioms reversed_lip
end Cyclic.Orders.Nil.Malcev.Frame
end
