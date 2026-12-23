import SharpShortTensor

/-! Symbolic expansion of the entire cube as a finite sum of characters.
Scalar coefficients may depend arbitrarily on the polynomial coefficients,
while the character list only depends on the support. -/

noncomputable section
namespace Cyclic.Sharp
open Finset MeasureTheory UnitAddTorus
open scoped ComplexConjugate BigOperators
set_option autoImplicit false

variable {k d : ℕ}

inductive Expansion (k d : ℕ) : (Poly d → CubeArgs k d → ℂ) → Prop
  | term (s : Poly d → ℂ) (a : Z d) (b : Fin k → Z d) :
      Expansion k d (fun c x => s c * tensor a b x)
  | add {f g} (hf : Expansion k d f) (hg : Expansion k d g) :
      Expansion k d (fun c x => f c x + g c x)

namespace Expansion
variable {f g : Poly d → CubeArgs k d → ℂ}

lemma const (z : ℂ) : Expansion k d (fun _ _ => z) := by
  simpa only [tensor_zero,mul_one] using
    Expansion.term (k := k) (d := d) (fun _ => z) 0 0

lemma mul_term (hf : Expansion k d f) (s : Poly d → ℂ) (a : Z d) (b : Fin k → Z d) :
    Expansion k d (fun c x => f c x * (s c * tensor a b x)) := by
  induction hf with
  | term t u v =>
    have h := Expansion.term (fun c => t c * s c) (u+a) (v+b)
    simp_rw [tensor_mul,mul_mul_mul_comm (t _) (s _)] at h
    exact h
  | add _ _ ih ig =>
    simp only [add_mul]
    exact ih.add ig

lemma mul (hf : Expansion k d f) (hg : Expansion k d g) :
    Expansion k d (fun c x => f c x * g c x) := by
  induction hg with
  | term s a b => exact hf.mul_term s a b
  | add _ _ ih ig => simp only [mul_add]; exact ih.add ig

lemma conjugate (hf : Expansion k d f) : Expansion k d (fun c x => conj (f c x)) := by
  induction hf with
  | term s a b =>
    simpa only [map_mul,tensor_neg] using Expansion.term (fun c => conj (s c)) (-a) (-b)
  | add _ _ ih ig => simp only [map_add]; exact ih.add ig

lemma twist (hf : Expansion k d f) (m : ℕ) :
    Expansion k d (fun c x => Gowers.twist m (f c x)) := by
  unfold Gowers.twist
  split
  · exact hf
  · exact hf.conjugate

lemma sum {ι : Type} (S : Finset ι) {F : ι → Poly d → CubeArgs k d → ℂ}
    (h : ∀ i, Expansion k d (F i)) : Expansion k d (fun c x => ∑ i ∈ S, F i c x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (k := k) (d := d) 0)
  | @insert i S hi ih => simp only [sum_insert hi]; exact (h i).add ih

lemma prod {ι : Type} (S : Finset ι) {F : ι → Poly d → CubeArgs k d → ℂ}
    (h : ∀ i, Expansion k d (F i)) : Expansion k d (fun c x => ∏ i ∈ S, F i c x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using (const (k := k) (d := d) 1)
  | @insert i S hi ih => simp only [prod_insert hi]; exact (h i).mul ih

lemma trig_cube (S : Finset (Z d)) : Expansion k d (fun c => cubeFn k (trig S c)) := by
  unfold cubeFn Gowers.cube
  apply Expansion.prod
  intro w
  apply Expansion.twist
  unfold trig
  apply Expansion.sum
  intro j
  simp_rw [vertex_tensor]
  exact term _ _ _

lemma continuous (hf : Expansion k d f) (c : Poly d) : Continuous (f c) := by
  induction hf with
  | term s a b => exact continuous_const.mul (tensor_continuous _ _)
  | add _ _ ih ig => exact ih.add ig

lemma integrable (hf : Expansion k d f) (c : Poly d) :
    Integrable (f c) (cubeMeasure k d) :=
  (hf.continuous c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem exact_grid (h : Expansion k d f) :
    ∃ N : ℕ, ∀ (p : ℕ) [NeZero p], N ≤ p → ∀ c,
      (∫ x, f c x ∂cubeMeasure k d) = 𝔼 y, f c (embedArgs p k d y) := by
  induction h with
  | term s a b =>
    obtain ⟨N,hN⟩ := tensor_exact a b
    refine ⟨N,?_⟩
    intro p _ hp c
    rw [integral_const_mul,hN p hp,Finset.mul_expect]
  | add hf hg ih ig =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := ig
    refine ⟨max A B,?_⟩
    intro p _ hp c
    rw [integral_add (hf.integrable c) (hg.integrable c),expect_add_distrib,
      hA p (le_trans (le_max_left _ _) hp), hB p (le_trans (le_max_right _ _) hp)]

end Expansion

#print axioms Expansion.trig_cube
#print axioms Expansion.exact_grid
end Cyclic.Sharp
end
