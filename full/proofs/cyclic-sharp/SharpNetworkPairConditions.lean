import SharpNetworkPairDefs
import SharpNetworkGCS

/-! Pairing two sections subtracts their bilinear forms and integer
commutator matrices. Translation contributes a phase to automorphy. -/

noncomputable section
namespace Cyclic.Sharp.Twist
open MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate Pointwise Matrix
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}

variable {F G : Family d}

lemma regular_pair (hf : Regular F) (hg : Regular G) (t : Vec d) :
    Regular (paired F G t) := by
  constructor
  · intro w
    exact (hf.meas w).mul (Complex.continuous_conj.measurable.comp
      ((hg.meas w).comp (measurable_id.add measurable_const)))
  · intro w
    obtain ⟨C,hC⟩ := hf.bounded w
    obtain ⟨D,hD⟩ := hg.bounded w
    refine ⟨C*D,fun x => ?_⟩
    rw [paired,norm_mul,Complex.norm_conj]
    exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))

lemma dot_sub (k l : Z d) (x : Vec d) : dot (k-l) x = dot k x - dot l x := by
  simp [dot,sub_mul,sum_sub_distrib]

theorem pair_condition {M₁ M₂ : IMat d} {B₁ B₂ : Vec d → Vec d → ℝ}
    {θ₁ θ₂ : Z d → ℂ} {f g : Vec d → ℂ} (hf : Conditions M₁ B₁ θ₁ f)
    (hg : Conditions M₂ B₂ θ₂ g) (t : Vec d) :
    Conditions (M₁-M₂) (B₁-B₂)
      (fun n => θ₁ n * conj (θ₂ n * Gowers.e (B₂ t (castZ n))))
      (fun x => f x * conj (g (x+t))) := by
  refine ⟨hf.measurable_pairing.sub hg.measurable_pairing,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y z
    simp only [Pi.sub_apply,hf.add_left,hg.add_left]
    abel
  · intro x y z
    simp only [Pi.sub_apply,hf.add_right,hg.add_right]
    abel
  · intro n x
    rw [Matrix.sub_mulVec,dot_sub,hf.matrix,hg.matrix]
    simp only [Pi.sub_apply]
    abel
  · intro n
    rw [norm_mul,Complex.norm_conj,norm_mul,hf.norm_phase,hg.norm_phase,phase_norm,
      one_mul,one_mul]
  · exact hf.measurable.mul (Complex.continuous_conj.measurable.comp
      (hg.measurable.comp (measurable_id.add measurable_const)))
  · obtain ⟨C,hC⟩ := hf.bounded
    obtain ⟨D,hD⟩ := hg.bounded
    refine ⟨C*D,fun x => ?_⟩
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
  · intro x n
    dsimp only [Pi.sub_apply]
    rw [hf.shift,add_right_comm x (castZ n) t,hg.shift,hg.add_left,sub_eq_add_neg,
      phase_add,phase_add,Gowers.e_neg]
    simp only [map_mul]
    ring

theorem paired_conditions (h : PairCondition M B F G) (t : Vec d) :
    ∃ θ, Affine θ ∧ ∀ w, Conditions M B (θ w) (paired F G t w) := by
  obtain ⟨M₁,M₂,B₁,B₂,θ₁,θ₂,h₁,h₂,hm,hb,hθ⟩ := h
  refine ⟨_,hθ t,fun w => ?_⟩
  have he := pair_condition (h₁ w) (h₂ w) t
  rw [hm,hb] at he
  exact he

theorem paired_CS (h : PairCondition M B F G) (t : Vec d) :
    ‖mixedMean (paired F G t)‖^8 ≤ ∏ w, ‖cubeMean (paired F G t w)‖ := by
  obtain ⟨θ,ha,hc⟩ := paired_conditions h t
  exact mixed_CS_pow hc ha

#print axioms pair_condition
#print axioms paired_conditions
#print axioms paired_CS

end Cyclic.Sharp.Twist
end
