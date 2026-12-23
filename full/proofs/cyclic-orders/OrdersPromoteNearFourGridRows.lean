import OrdersPromoteNearFourGridSelect

/-! The selected differences need only be controlled on the retained
coordinate space. There their unperturbed restriction is diagonal
with nonzero integer diagonal entries. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Grid
open Finset Module
open scoped Classical
set_option autoImplicit false
variable {n d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Finset (Fin d)} {S : Grid n d → Prop} {σ : ℝ}
    (b : OrthonormalBasis (Fin d) ℝ E) {θ : Grid n d → E}

def synthOn (T : Finset (Fin d)) : (T → ℝ) →ₗ[ℝ] E :=
  Fintype.linearCombination ℝ (fun i : T => b i)

lemma synthOn_apply (v : T → ℝ) :
    synthOn b T v = ∑ i : T, v i • b i := Fintype.linearCombination_apply _ _ _

lemma synth_inner (a : Grid n d) (l : Fin d) :
    inner ℝ (synth b a) (b l) = ((a l).val:ℝ) := by
  simp [synth,sum_inner,real_inner_smul_left,b.inner_eq_ite]

lemma synthOn_inner (i : T) (v : T → ℝ) : inner ℝ (b i) (synthOn b T v) = v i := by
  rw [synthOn_apply,inner_sum,sum_eq_single_of_mem i (mem_univ _),real_inner_smul_right,
    b.inner_eq_one,mul_one]
  intro j _ hj
  rw [real_inner_smul_right,b.inner_eq_zero (fun e => hj (Subtype.ext e.symm)),mul_zero]

lemma synthOn_norm (v : T → ℝ) : ‖synthOn b T v‖ ≤ ∑ i, |v i| := by
  rw [synthOn_apply]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,b.norm_eq_one,mul_one]

lemma nat_gap {i j : Fin (2^n)} (h : i ≠ j) : 1 ≤ |(i.val:ℝ)-j.val| := by
  have hn : i.val ≠ j.val := fun h' => h (Fin.ext h')
  rcases lt_or_gt_of_ne hn with hi|hj
  · have h' : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast hi
    linarith only [h',neg_le_abs ((i.val:ℝ)-j.val)]
  have h' : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast hj
  linarith only [h',le_abs_self ((i.val:ℝ)-j.val)]

variable (P : Probes S T)

lemma diagonal (v : T → ℝ) (i : T) :
    inner ℝ (synth b (P.a i) - synth b (P.b i)) (synthOn b T v) =
      v i * (((P.a i i).val:ℝ) - (P.b i i).val) := by
  rw [synthOn_apply,inner_sum,sum_eq_single_of_mem i (mem_univ _),real_inner_smul_right,
    inner_sub_left,synth_inner,synth_inner]
  intro j _ hj
  rw [real_inner_smul_right,inner_sub_left,synth_inner,synth_inner,P.off i j hj,sub_self,mul_zero]

def rows (θ : Grid n d → E) : E →ₗ[ℝ] (T → ℝ) :=
  LinearMap.pi (fun i => (innerSL ℝ (θ (P.a i) - θ (P.b i))).toLinearMap)

lemma rows_apply (x : E) (i : T) :
    rows P θ x i = inner ℝ (θ (P.a i) - θ (P.b i)) x := rfl

lemma coordinate (hσ : 0 < σ)
    (ht : ∀ a, ‖θ a - σ • synth b a‖ ≤ σ / (8*((d:ℝ)+1)))
    (v : T → ℝ) (i : T) :
    σ*|v i| ≤ |rows P θ (synthOn b T v) i| + σ / (4*((d:ℝ)+1)) * ‖synthOn b T v‖ := by
  let y := synthOn b T v
  let z := θ (P.a i) - θ (P.b i)
  let w := σ • (synth b (P.a i) - synth b (P.b i))
  have hn : ‖z-w‖ ≤ σ / (4*((d:ℝ)+1)) := by
    rw [show z-w = (θ (P.a i) - σ • synth b (P.a i)) -
      (θ (P.b i) - σ • synth b (P.b i)) by unfold z w;rw [smul_sub];abel]
    refine (norm_sub_le _ _).trans ((add_le_add (ht _) (ht _)).trans_eq ?_)
    field_simp;ring
  have he : σ*|v i| ≤ |inner ℝ w y| := by
    unfold w y
    rw [real_inner_smul_left,diagonal,abs_mul,abs_of_pos hσ,abs_mul]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg _)
      (nat_gap (P.diagonal i))) hσ.le
  have h₁ : |inner ℝ (z-w) y| ≤ σ / (4*((d:ℝ)+1)) * ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  refine he.trans ?_
  rw [rows_apply]
  change |inner ℝ w y| ≤ |inner ℝ z y| + _
  rw [inner_sub_left] at h₁
  have hh := abs_sub_le (inner ℝ w y) (inner ℝ z y) 0
  rw [sub_zero,sub_zero,abs_sub_comm,add_comm] at hh
  exact hh.trans (add_le_add le_rfl h₁)

#print axioms coordinate
end Cyclic.Orders.NearFour.Metric.Grid
end
