import SharpGowersEdgeEstimate
import SharpNetworkPair

/-!
The mixed four-cube bound. The gain is available for any specified
direction with a large difference of commutator matrices. The phases
need only have affine ratios across the parallel pairs of faces.
-/
noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {d : ℕ} {M : Corner4 → IMat d} {B : Forms4 d} {θ : Phases4 d} {F : Family4 d}

def phaseRatios (θ : Phases4 d) : Prop :=
  ∀ i, Affine (fun w n => θ (low i w) n * conj (θ (high i w) n))

structure QuadraticJoint {d : ℕ} (M : Corner4 → IMat d) (B : Forms4 d)
    (θ : Phases4 d) (F : Family4 d) : Prop where
  conditions : ∀ w, Conditions (M w) (B w) (θ w) (F w)
  matrix : affine4 M
  form : affine4 B
  phase : phaseRatios θ

theorem Joint.quadratic (h : Joint M B θ F) : QuadraticJoint M B θ F := by
  refine ⟨h.conditions,h.matrix,h.form,?_⟩
  intro i w j k n hjk
  have he : ∀ a b c d : ℂ, (a * conj b)*(c*conj d) = (a*c) * conj (b*d) := by
    intros; rw [map_mul]; ring
  simp only [low_insert,high_insert]
  have ha := h.phase (low i w) _ _ n (i.succAbove_right_injective.ne hjk)
  have hb := h.phase (high i w) _ _ n (i.succAbove_right_injective.ne hjk)
  rw [he,he,ha,hb]

theorem QuadraticJoint.pair (h : QuadraticJoint M B θ F) (i : Fin 4) :
    PairCondition (M ∅ - M {i}) (B ∅ - B {i}) (lowerFace F i) (upperFace F i) := by
  refine ⟨M ∘ low i,M ∘ high i,B ∘ low i,B ∘ high i,θ ∘ low i,θ ∘ high i,
    fun w => h.conditions _,fun w => h.conditions _,h.matrix.edge i,h.form.edge i,?_⟩
  intro t w j k n hjk
  let u := i.succAbove j
  let v := i.succAbove k
  have huv : u ≠ v := Fin.succAbove_right_injective.ne hjk
  have hc := congrFun (congrFun (h.form (high i w) u v huv) t) (castZ n)
  simp only [Pi.add_apply] at hc
  have ha := h.phase i w j k n hjk
  simp only [low_insert,high_insert] at ha
  simp only [pairPhase,Function.comp_apply,low_insert,high_insert]
  have he : ∀ a b c d e f : ℂ, (a*conj (b*c))*(d*conj (e*f)) =
      (a*conj b*(d*conj e)) * conj (c*f) := by intros; simp only [map_mul]; ring
  rw [he,he,ha,← phase_add,← phase_add,hc]

theorem QuadraticJoint.estimate (h : QuadraticJoint M B θ F) (i : Fin 4) {gain : ℝ}
    (hg : 0 ≤ gain)
    (hh : ∀ {φ : Z d → ℂ} {g : Vec d → ℂ},
      Conditions (M ∅ - M {i}) (B ∅ - B {i}) φ g → ‖cubeMean g‖ ≤ gain * normSq g^4) :
    ‖mean4 F‖ ≤ gain * majorant F := by
  rw [slice F i (fun w => (h.conditions w).measurable) (fun w => (h.conditions w).bounded)]
  refine integrate_pairs h.conditions i hg _ fun t => ?_
  apply (paired_CS (h.pair i) (Ext.rep t)).trans
  obtain ⟨φ,_,hφ⟩ := paired_conditions (h.pair i) (Ext.rep t)
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun w _ => hh (hφ w)

theorem QuadraticJoint.bound (h : QuadraticJoint M B θ F) : ‖mean4 F‖ ≤ majorant F := by
  have he := h.estimate 0 zero_le_one (fun h' => by rw [one_mul]; exact h'.cube_le)
  simpa only [one_mul] using he

theorem Joint.bound (h : Joint M B θ F) : ‖mean4 F‖ ≤ majorant F := h.quadratic.bound

theorem quadratic_edge_bound :
    ∃ C : ℕ, ∀ {d n : ℕ} {M : Corner4 → IMat d} {B : Forms4 d} {θ : Phases4 d} {F : Family4 d},
      2 ≤ n → QuadraticJoint M B θ F → ∀ i : Fin 4, C*n < (M ∅ - M {i}).rank →
      ‖mean4 F‖ ≤ eps n * majorant F := by
  obtain ⟨C,hC⟩ := relative_bound
  refine ⟨C,?_⟩
  intro d n M B θ F hn h i hi
  exact h.estimate i (by unfold eps; positivity) (fun h' => hC hn h' hi)

theorem edge_bound :
    ∃ C : ℕ, ∀ {d n : ℕ} {M : Corner4 → IMat d} {B : Forms4 d} {θ : Phases4 d} {F : Family4 d},
      2 ≤ n → Joint M B θ F → ∀ i : Fin 4, C*n < (M ∅ - M {i}).rank →
      ‖mean4 F‖ ≤ eps n * majorant F := by
  obtain ⟨C,hC⟩ := quadratic_edge_bound
  exact ⟨C, fun hn h => hC hn h.quadratic⟩

#print axioms Joint.bound
#print axioms quadratic_edge_bound
#print axioms edge_bound
end Cyclic.Sharp.Twist
