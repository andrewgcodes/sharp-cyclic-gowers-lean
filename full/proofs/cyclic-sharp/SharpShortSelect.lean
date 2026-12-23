import SharpShortSelectMeasure
import SharpShortSelectFinite

/-! Detection of a popular coefficient and two lifts above a positive
set of horizontal pairs. The two lifts and the frequency are chosen
simultaneously, leaving only finitely many possible frequencies. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory UnitAddTorus Finset
open scoped Classical ENNReal
set_option autoImplicit false
variable {d m t n : ℕ} {M : Mat d m}

lemma square_sum_bound {I : Type} {f : I → ℝ} (hp : ∀ i, 0 ≤ f i)
    (hs : Summable f) (ht : (∑' i, f i) ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ i, f i ≤ c) :
    Summable (fun i => (f i)^2) ∧ (∑' i, (f i)^2) ≤ c := by
  have h (i) : f i ^ 2 ≤ c*f i := by rw [sq]; exact mul_le_mul_of_nonneg_right (hb i) (hp i)
  have h' := hs.mul_left c
  have hsq := h'.of_nonneg_of_le (fun i => sq_nonneg _) h
  refine ⟨hsq,(hsq.tsum_le_tsum h h').trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_of_le_one_right hc ht

lemma eps_twice (hn : 2 ≤ n) : eps (2*n) + eps (2*n) < eps n := by
  have hh : (2:ℝ) < 2^n := by
    exact lt_of_lt_of_le (by norm_num : (2:ℝ) < 2^2) (pow_le_pow_right₀ (by norm_num) hn)
  rw [eps,eps,two_mul,pow_add,← add_div,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right hh (by positivity : 0 < (2:ℝ)^n)]

theorem select_lifts (hn : 2 ≤ n) (M : Mat d m) (w : (Ext M × Ext M) → Z t → ℝ)
    (hw : ∀ k, Measurable (fun q => w q k)) (hp : ∀ q k, 0 ≤ w q k)
    (hs : ∀ a, Summable (fun i : (Z m × Z m) × Z t => w (qa M a i.1) i.2))
    (ht : ∀ a, (∑' i : (Z m × Z m) × Z t, w (qa M a i.1) i.2) ≤ 1)
    (he : eps n ≤ ∫ q, (∑' k, (w q k)^2) ∂(Ext.μ M).prod (Ext.μ M)) :
    ∃ (E : TorusPair d → Prop) (γ : TorusPair d → Z t) (q : TorusPair d → Ext M × Ext M),
      MeasurableSet {a | E a} ∧ Measurable γ ∧ (Set.range γ).Finite ∧ Measurable q ∧
      (∀ a, (q a).1.base = a 0) ∧ (∀ a, (q a).2.base = a 1) ∧
      eps (2*n) ≤ (steps 2 d).real {a | E a} ∧ ∀ a, E a → eps (2*n) ≤ w (q a) (γ a) := by
  let I := (Z m × Z m) × Z t
  let δ := eps (2*n)
  have hδ : 0 ≤ δ := by unfold δ eps; positivity
  let b (a : TorusPair d) (i : I) := w (qa M a i.1) i.2
  let A := fun i : I => {a | δ ≤ b a i}
  let B := ⋃ i, A i
  have hA (i) : MeasurableSet (A i) :=
    measurableSet_le measurable_const ((hw i.2).comp (qa_fixed M i.1))
  have hB : MeasurableSet B := MeasurableSet.iUnion hA
  let F (q : Ext M × Ext M) := ∑' k, (w q k)^2
  have hi : Integrable F ((Ext.μ M).prod (Ext.μ M)) := by
    by_contra h
    have he' : eps n ≤ ∫ q, F q ∂(Ext.μ M).prod (Ext.μ M) := he
    rw [integral_undef h] at he'
    exact (show 0 < eps n by unfold eps; positivity).not_ge he'
  have hpt (a : TorusPair d) : (∑' l, F (qa M a l)) ≤ δ + B.indicator (fun _ => (1:ℝ)) a := by
    have hp' (i : I) : 0 ≤ b a i := hp _ _
    have hs' : Summable (b a) := hs a
    have ht' : (∑' i, b a i) ≤ 1 := ht a
    have h1 (i : I) : b a i ≤ 1 := (hs'.le_tsum i (fun j _ => hp' j)).trans ht'
    obtain ⟨hi',hh⟩ := square_sum_bound hp' hs' ht' zero_le_one h1
    have heq : (∑' l, F (qa M a l)) = ∑' i : I, (b a i)^2 := hi'.tsum_prod.symm
    rw [heq]
    by_cases ha : a ∈ B
    · rw [Set.indicator_of_mem ha]
      exact hh.trans (le_add_of_nonneg_left hδ)
    · rw [Set.indicator_of_notMem ha,add_zero]
      exact (square_sum_bound hp' hs' ht' hδ (fun i =>
        le_of_not_ge fun hh => ha (Set.mem_iUnion.mpr ⟨i,hh⟩))).2
  obtain ⟨hI,heq⟩ := qa_fubini hi
  have hi' : Integrable (fun _ : TorusPair d => δ) (steps 2 d) := integrable_const _
  have hj : Integrable (B.indicator (fun _ : TorusPair d => (1:ℝ))) (steps 2 d) :=
    (integrable_const _).indicator hB
  have hh := (he.trans_eq heq).trans (integral_mono hI (hi'.add hj) hpt)
  simp only [Pi.add_apply] at hh
  rw [integral_add hi' hj,integral_const,probReal_univ,one_smul,integral_indicator_const _ hB,
    smul_eq_mul,mul_one] at hh
  have hbig : δ < (steps 2 d).real B := lt_of_add_lt_add_left ((eps_twice hn).trans_le hh)
  obtain ⟨E,j,hE,hj',hr,hv,hjE⟩ := choose_popular (steps 2 d) hA hδ hbig
  refine ⟨(· ∈ E),fun a => (j a).2,fun a => qa M a (j a).1,hE,hj'.snd,?_,
    (qa_measurable M).comp (measurable_id.prodMk hj'.fst),fun _ => rfl,fun _ => rfl,hv,hjE⟩
  exact (hr.image Prod.snd).subset (by rintro _ ⟨a,rfl⟩; exact ⟨j a,Set.mem_range_self _,rfl⟩)

#print axioms select_lifts
end Cyclic.Sharp.Fibre
end
