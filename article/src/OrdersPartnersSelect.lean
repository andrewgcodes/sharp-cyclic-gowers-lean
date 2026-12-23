import OrdersTorusDefs

noncomputable section
namespace Cyclic.Orders.Toral
open Finset Sharp MeasureTheory Filter
open scoped Classical BigOperators ENNReal
set_option autoImplicit false

namespace Selection

variable {A K : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
variable {P : A → K → ℝ} {δ : ℝ} {n : ℕ}

lemma dyadic_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma dyadic_small (hn : 2 ≤ n) : 2 * eps (2*n) < eps n := by
  have h : (2:ℝ) < 2^n :=
    lt_of_lt_of_le (by norm_num : (2:ℝ) < 2^2) (pow_le_pow_right₀ (by norm_num) hn)
  rw [eps,eps,two_mul n,pow_add,← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity)
    (by positivity),one_mul]
  exact mul_lt_mul_of_pos_right h (by positivity)

lemma coord_le {p : K → ℝ} (h₀ : ∀ k, 0 ≤ p k) (hs : Summable p)
    (hb : ∑' k, p k ≤ 1) (k : K) : p k ≤ 1 :=
  (hs.le_tsum k (fun j _ => h₀ j)).trans hb

lemma square_le {p : K → ℝ} (h₀ : ∀ k, 0 ≤ p k) (hs : Summable p)
    (hb : ∑' k, p k ≤ 1) (hd : 0 ≤ δ) (h : ∀ k, p k ≤ δ) :
    (∑' k, p k ^ 2) ≤ δ := by
  have he (k : K) : p k ^ 2 ≤ δ * p k := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h k) (h₀ k)
  have hi := hs.mul_left δ
  apply (Summable.tsum_le_tsum he
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) he hi) hi).trans
  rw [tsum_mul_left]
  exact mul_le_of_le_one_right hd hb

/-- Pointwise control by a threshold plus a detection indicator.
No regularity of the infinite sum is required to use this direction
of the integral inequality. -/
theorem detect [Countable K]
    (hp : ∀ k, Measurable (fun x => P x k)) (h₀ : ∀ x k, 0 ≤ P x k)
    (hs : ∀ x, Summable (P x)) (hb : ∀ x, ∑' k, P x k ≤ 1)
    (hd : 0 ≤ δ) (hl : 2*δ < ∫ x, ∑' k, P x k ^ 2 ∂μ) :
    δ < μ.real {x | ∃ k, δ ≤ P x k} := by
  let E := {x | ∃ k, δ ≤ P x k}
  have hE : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun k => measurableSet_le measurable_const (hp k))
  have he (x : A) : (∑' k, P x k ^ 2) ≤ δ + E.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact (square_le (h₀ x) (hs x) (hb x) zero_le_one
        (coord_le (h₀ x) (hs x) (hb x))).trans (le_add_of_nonneg_left hd)
    · rw [Set.indicator_of_notMem hx,add_zero]
      exact square_le (h₀ x) (hs x) (hb x) hd (fun k => le_of_not_gt (fun h => hx ⟨k,h.le⟩))
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hE
  have ht := hl.trans_le (integral_mono_of_nonneg
    (ae_of_all μ fun _ => tsum_nonneg fun _ => sq_nonneg _) ((integrable_const δ).add hi)
    (ae_of_all μ he))
  simp only [Pi.add_apply] at ht
  rw [integral_add (integrable_const _) hi,integral_const,integral_indicator_const _ hE] at ht
  simp only [Measure.real_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul,mul_one] at ht
  change δ < μ.real E
  rw [Measure.real_def]
  linarith

/-- Pass from a countable cover to a finite one after taking the measure. -/
lemma finite_detect [Countable K] (hd : 0 ≤ δ)
    (hl : δ < μ.real {x | ∃ k, δ ≤ P x k}) :
    ∃ S : Finset K, δ ≤ μ.real {x | ∃ k ∈ S, δ ≤ P x k} := by
  let E := fun S : Finset K => {x | ∃ k ∈ S, δ ≤ P x k}
  have hm : Monotone E := by
    intro S T hST x
    rintro ⟨k,hk,h⟩
    exact ⟨k,hST hk,h⟩
  have he : {x | ∃ k, δ ≤ P x k} = ⋃ S, E S := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨{k},k,mem_singleton_self _,hk⟩
    · rintro ⟨S,k,_,hk⟩
      exact ⟨k,hk⟩
  have ht := (ENNReal.ofReal_lt_iff_lt_toReal hd (measure_ne_top μ _)).mpr hl
  rw [he,hm.measure_iUnion,lt_iSup_iff] at ht
  obtain ⟨S,hS⟩ := ht
  exact ⟨S,((ENNReal.ofReal_lt_iff_lt_toReal hd (measure_ne_top μ _)).mp hS).le⟩

lemma selector [MeasurableSpace K] [Nonempty K] (hp : ∀ k, Measurable (fun x => P x k))
    (δ : ℝ) (S : Finset K) :
    ∃ γ : A → K, Measurable γ ∧ (Set.range γ).Finite ∧
      ∀ x, (∃ k ∈ S, δ ≤ P x k) → δ ≤ P x (γ x) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨k⟩ := ‹Nonempty K›
    refine ⟨fun _ => k,measurable_const,(Set.finite_singleton k).subset ?_,by simp⟩
    rintro _ ⟨x,rfl⟩
    exact Set.mem_singleton _
  | @insert k S _ ih =>
    obtain ⟨γ,hm,hf,he⟩ := ih
    refine ⟨fun x => if δ ≤ P x k then k else γ x,Measurable.ite
      (measurableSet_le measurable_const (hp k)) measurable_const hm,?_,?_⟩
    · apply (hf.insert k).subset
      rintro _ ⟨x,rfl⟩
      dsimp only
      split
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_range_self x)
    · rintro x ⟨l,hl,hx⟩
      dsimp only
      split
      next h => exact h
      next h =>
        rcases mem_insert.mp hl with rfl|hl
        · exact (h hx).elim
        exact he x ⟨l,hl,hx⟩

theorem select [Countable K] [MeasurableSpace K] [Nonempty K] (hn : 2 ≤ n)
    (hp : ∀ k, Measurable (fun x => P x k)) (h₀ : ∀ x k, 0 ≤ P x k)
    (hs : ∀ x, Summable (P x)) (hb : ∀ x, ∑' k, P x k ≤ 1)
    (hl : eps n ≤ ∫ x, ∑' k, P x k ^ 2 ∂μ) :
    ∃ (E : A → Prop) (γ : A → K), MeasurableSet {x | E x} ∧ Measurable γ ∧
      (Set.range γ).Finite ∧ eps (2*n) ≤ μ.real {x | E x} ∧
      ∀ x, E x → eps (2*n) ≤ P x (γ x) := by
  have hd := (dyadic_pos (2*n)).le
  obtain ⟨S,hS⟩ := finite_detect hd (detect hp h₀ hs hb hd ((dyadic_small hn).trans_le hl))
  obtain ⟨γ,hm,hf,he⟩ := selector hp (eps (2*n)) S
  refine ⟨fun x => ∃ k ∈ S, eps (2*n) ≤ P x k,γ,?_,hm,hf,hS,he⟩
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ∈ S
  · simp only [hk,true_and]
    exact measurableSet_le measurable_const (hp k)
  simp [hk]

#print axioms select
end Selection

end Cyclic.Orders.Toral
end
