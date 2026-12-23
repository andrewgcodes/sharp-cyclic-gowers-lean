import NetworkPrune
import Sampling

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open CyclicSampling

variable {I : Type} [Fintype I] [DecidableEq I]

def centered (P : H → Prop) (x : H) : ℝ :=
  (if P x then size H else 0) - num P

omit [AddCommGroup H] in
lemma centered_zero (P : H → Prop) : ∑ x, centered P x = 0 := by
  simp only [centered,sum_sub_distrib,← num_mul,sum_const,card_univ,nsmul_eq_mul]
  unfold size
  ring

omit [AddCommGroup H] in
lemma centered_sq (P : H → Prop) : ∑ x, centered P x ^ 2 ≤ size H ^ 2 * num P := by
  have h (x : H) : centered P x ^ 2 =
      (if P x then size H ^ 2 - 2 * size H * num P else 0) + num P ^ 2 := by
    unfold centered
    split <;> ring
  simp only [h,sum_add_distrib,← num_mul,sum_const,card_univ,nsmul_eq_mul]
  have h₀ := mul_nonneg (size_nonneg H) (sq_nonneg (num P))
  unfold size at *
  linarith

def missed (S : Finset (Finset I)) (P : H → Prop) (a : I → H) :=
  ∀ s ∈ S, ¬ P (sample s a)

/-- The individual second moment bound, in unnormalized counts. -/
lemma miss_one (S : Finset (Finset I)) (hS : ∀ s ∈ S, s.Nonempty)
    (hk : 0 < S.card) (P : H → Prop) :
    S.card * (num (missed S P) * num P) ≤ size (I → H) * size H := by
  rcases (num_nonneg P).eq_or_lt with hp|hp
  · rw [← hp,mul_zero,mul_zero]
    exact mul_nonneg (size_nonneg _) (size_nonneg _)
  have hk' : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hk
  have hn := size_pos H
  have h₁ : num (missed S P) * ((S.card:ℝ) * num P)^2 ≤
      ∑ a : I → H, (∑ s ∈ S, centered P (sample s a)) ^ 2 := by
    rw [num_mul]
    apply sum_le_sum
    intro a _
    split
    next h =>
      have e (s) (hs : s ∈ S) : centered P (sample s a) = -num P := by
        simp [centered,h s hs]
      rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_neg,neg_sq]
    next => exact sq_nonneg _
  have h₂ := variance_sum S hS (centered P) (centered_zero P)
  change size H * _ = (S.card:ℝ) * (size (I → H) * _) at h₂
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (centered_sq P) (size_nonneg (I → H))) hk'.le
  have h₄ := ((mul_le_mul_of_nonneg_left h₁ hn.le).trans_eq h₂).trans h₃
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hn hk') hp)
  linarith

def sums (a : I → H) (J : Finset I) : Finset H :=
  J.powerset.image (fun s => sample s a)

omit [Fintype I] [Fintype H] [DecidableEq I] in
lemma sums_card (a : I → H) (J : Finset I) : (sums a J).card ≤ 2^J.card :=
  card_image_le.trans_eq (card_powerset _)

omit [Fintype I] [Fintype H] in
lemma sums_decomp (a : I → H) (i : I) (J : Finset I) {s : H}
    (h : s ∈ sums a (insert i J)) :
    ∃ t ∈ sums a J, ∃ r ∈ ({0,a i} : Finset H), s = t + r := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  have h' := mem_powerset.mp hu
  by_cases hi : i ∈ u
  · have hsub : u.erase i ⊆ J := by
      intro k hk
      exact (mem_insert.mp (h' (mem_of_mem_erase hk))).resolve_left (ne_of_mem_erase hk)
    refine ⟨sample (u.erase i) a, mem_image_of_mem _ (mem_powerset.mpr hsub), a i, by simp, ?_⟩
    exact (sum_erase_add _ _ hi).symm
  · have hsub : u ⊆ J := by
      intro k hk
      exact (mem_insert.mp (h' hk)).resolve_left (by rintro rfl; contradiction)
    exact ⟨sample u a,mem_image_of_mem _ (mem_powerset.mpr hsub),0,by simp,(add_zero _).symm⟩


variable {L : Type}

omit [AddCommGroup H] in
lemma union_cost (A : Finset L) (P : L → H → Prop) (Q : L → Prop) :
    num (fun x => ∃ v ∈ A, P v x ∧ Q v) ≤ ∑ v ∈ A, if Q v then num (P v) else 0 := by
  have h (v : L) : (if Q v then num (P v) else 0) =
      ∑ x : H, if P v x ∧ Q v then (1:ℝ) else 0 := by
    by_cases he : Q v <;> simp [he,num_sum]
  simp only [h,num_sum (fun x => ∃ v ∈ A, P v x ∧ Q v)]
  rw [sum_comm (s := A)]
  apply sum_le_sum
  intro x _
  have hn (v : L) (_ : v ∈ A) : (0 : ℝ) ≤ if P v x ∧ Q v then 1 else 0 := by
    split <;> norm_num
  split
  next e =>
    obtain ⟨v,hv,h⟩ := e
    have hs := single_le_sum hn hv
    rw [if_pos h] at hs
    exact hs
  next => exact sum_nonneg hn

lemma miss_many (S : Finset (Finset I)) (hS : ∀ s ∈ S, s.Nonempty)
    (hk : 0 < S.card) (A : Finset L) (P : L → H → Prop) :
    ∃ a : I → H, S.card * num (fun x => ∃ v ∈ A, P v x ∧ missed S (P v) a) ≤
      A.card * size H := by
  let cost (a : I → H) (v : L) := if missed S (P v) a then num (P v) else 0
  have h (v : L) : (∑ a : I → H, (S.card:ℝ) * cost a v) ≤ size (I → H) * size H := by
    unfold cost
    rw [← mul_sum,← num_mul]
    exact miss_one S hS hk (P v)
  have hs : (∑ a : I → H, (S.card:ℝ) * ∑ v ∈ A, cost a v) ≤
      ∑ _ : I → H, (A.card:ℝ) * size H := by
    simp only [mul_sum]
    rw [sum_comm]
    apply (sum_le_sum (s := A) (fun v _ => h v)).trans_eq
    rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
    unfold size
    ring
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hs
  refine ⟨a,le_trans ?_ ha⟩
  exact mul_le_mul_of_nonneg_left (union_cost A P (fun v => missed S (P v) a))
    (Nat.cast_nonneg _)

/-- A direction tuple whose subset sums hit the alphabet outside a small set of vertices. -/
theorem hit (A : Finset L) (ha : A.card ≤ 2^n) (P : L → H → Prop) :
    ∃ (a : Fin (n+10) → H) (F : H → Prop), num F ≤ size H / 100 ∧
      ∀ x, ¬ F x → ∀ v ∈ A, P v x → ∃ t ∈ sums a univ, P v t := by
  let S := (univ : Finset (Finset (Fin (n+10)))).erase ∅
  have hk : S.card = 2^(n+10) - 1 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_finset,Fintype.card_fin]
  have hq : 100 * 2^n ≤ S.card := by
    rw [hk,pow_add]
    have : 0 < (2:ℕ)^n := by positivity
    omega
  have h₀ : 0 < S.card := lt_of_lt_of_le (by positivity) hq
  have hne : ∀ s ∈ S, s.Nonempty := fun _ hs => nonempty_iff_ne_empty.mpr (ne_of_mem_erase hs)
  obtain ⟨a,h⟩ := miss_many S hne h₀ A P
  let F := fun x => ∃ v ∈ A, P v x ∧ missed S (P v) a
  refine ⟨a,F,?_,?_⟩
  · have h₁ : 100 * (A.card:ℝ) ≤ S.card := by exact_mod_cast (Nat.mul_le_mul_left 100 ha).trans hq
    have h₂ := mul_le_mul_of_nonneg_right h₁ (size_nonneg H)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h₀ : 0 < (S.card : ℝ))
    unfold F
    linarith
  · intro x hx v hv hvx
    by_contra hno
    apply hx
    refine ⟨v,hv,hvx,?_⟩
    intro s _ hs
    exact hno ⟨sample s a,mem_image_of_mem _ (mem_powerset.mpr (subset_univ _)),hs⟩

#print axioms hit

end Cyclic.Network
end
