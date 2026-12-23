import OrdersFibreNearFourEnergyDefs

/-! Before maximizing energy, keep the points with small individual
bad-label probability. Then every nonempty subset of these points
is still good on at least half the label event. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

namespace Energy
open Cube (len len_pos len_nonneg)
variable {I X : Type} [Fintype I] {S : Finset X} {p : Law I} {E : I → Prop}
  {R : I → X → Prop}

def miss (p : Law I) (E : I → Prop) (R : I → X → Prop) (x : X) :=
  p.probability (fun i => E i ∧ ¬R i x)

def loss (E : I → Prop) (R : I → X → Prop) (S : Finset X) (i : I) :=
  if E i then len (S.filter fun x => ¬ R i x) else 0

lemma double_count (p : Law I) (E : I → Prop) (R : I → X → Prop) (S : Finset X) :
    ∑ x ∈ S, miss p E R x = p.avg (loss E R S) := by
  simp only [miss,Law.probability,Law.avg]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  by_cases he : E i
  · simp [he,loss,len,sum_ite]
  · simp [he,loss]

lemma filter_compl (S : Finset X) (P : X → Prop) :
    len (S.filter P) + len (S.filter fun x => ¬P x) = len S := by
  unfold len
  rw [← Nat.cast_add,card_filter_add_card_filter_not]

lemma prune (hp : 0 < p.probability E)
    (h : ∀ i, E i → (1-1/16384)*len S ≤ len (S.filter (R i))) :
    ∃ T ⊆ S, len S ≤ 2*len T ∧ ∀ x ∈ T, miss p E R x ≤ p.probability E/8192 := by
  let good := fun x => miss p E R x ≤ p.probability E/8192
  have h₀ : (∑ x ∈ S, miss p E R x) ≤ len S/16384 * p.probability E := by
    rw [double_count,Law.probability,← Law.avg_smul]
    refine p.avg_mono fun i _ => ?_
    by_cases he : E i
    · simp only [loss,if_pos he,mul_one]
      linarith only [h i he,filter_compl S (R i)]
    · simp [loss,he]
  have h₁ : (∑ _ ∈ S.filter (fun x => ¬good x), p.probability E/8192)
      ≤ ∑ x ∈ S, miss p E R x := by
    apply (sum_le_sum (g := miss p E R) (fun x hx =>
      (not_le.mp (mem_filter.mp hx).2).le)).trans
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro x _ _
    exact p.le_avg fun _ _ => by split <;> norm_num
  rw [sum_const,nsmul_eq_mul] at h₁
  change len (S.filter fun x => ¬good x) * _ ≤ _ at h₁
  have h₂ : 2 * len (S.filter fun x => ¬good x) ≤ len S := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [h₁,h₀]
  refine ⟨S.filter good,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  linarith only [filter_compl S good,h₂]

lemma retain (hs : S.Nonempty) (h : ∀ x ∈ S, miss p E R x ≤ p.probability E/8192) :
    ∃ E' : I → Prop, (∀ i, E' i → E i) ∧ p.probability E / 2 ≤ p.probability E' ∧
      ∀ i, E' i → 4096 * len (S.filter fun x => ¬ R i x) ≤ len S := by
  let E' := fun i => E i ∧ 4096 * len (S.filter fun x => ¬R i x) ≤ len S
  have h₁ : p.avg (loss E R S) ≤ len S * (p.probability E/8192) := by
    rw [← double_count,len,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum h
  have h₂ : len S * p.probability E ≤
      len S * p.probability E' + 4096 * p.avg (loss E R S) := by
    rw [Law.probability,Law.probability,← Law.avg_smul,← Law.avg_smul,← Law.avg_smul,
      ← Law.avg_add]
    refine p.avg_mono fun i _ => ?_
    by_cases he : E i
    · by_cases hl : 4096 * len (S.filter fun x => ¬ R i x) ≤ len S
      · rw [if_pos he,if_pos (show E' i from ⟨he,hl⟩),loss,if_pos he]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (len_nonneg _))
      · rw [if_pos he,if_neg (show ¬E' i from fun hh => hl hh.2),loss,if_pos he]
        linarith only [not_le.mp hl]
    · simp [E',he,loss]
  refine ⟨E',fun _ hi => hi.1,?_,fun _ hi => hi.2⟩
  apply le_of_mul_le_mul_left _ (len_pos hs)
  linarith only [h₁,h₂]

#print axioms prune
#print axioms retain
end Energy
end Cyclic.Orders.NearFour
end
