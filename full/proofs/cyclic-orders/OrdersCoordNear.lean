import OrdersNearDefs
import OrdersDescentChord
import OrdersGowersBoolean

/-! Pairwise uniformity for any two distinct vertices of the
completed cube, including over even order groups. The full cube
alternating identity then forces a large second scalar coordinate. -/
noncomputable section
namespace Cyclic.Orders.Near
open Finset CyclicSampling
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k : ℕ} {H : Type} [AddCommGroup H] [Fintype H]

omit [Fintype H] in
theorem pair_surjective (i j : Word d) (hij : i ≠ j) :
    Function.Surjective (fun x : Params d H => (slot i x,slot j x)) := by
  rintro ⟨a,b⟩
  by_cases h : i ⊆ j
  · obtain ⟨u,hj,hi⟩ := not_subset.mp (show ¬j ⊆ i from fun hh => hij (Subset.antisymm h hh))
    refine ⟨(pulse u (b-a),a),?_⟩
    change (a + sample i (pulse u (b-a)), a + sample j (pulse u (b-a))) = (a,b)
    rw [sample_pulse,sample_pulse,if_neg hi,if_pos hj,add_zero,add_sub_cancel]
  obtain ⟨u,hi,hj⟩ := not_subset.mp h
  refine ⟨(pulse u (a-b),b),?_⟩
  change (b + sample i (pulse u (a-b)), b + sample j (pulse u (a-b))) = (a,b)
  rw [sample_pulse,sample_pulse,if_pos hi,if_neg hj,add_zero,add_sub_cancel]

theorem pair_uniform (i j : Word d) (hij : i ≠ j) :
    (Law.unif (Params d H)).map (fun x => (slot i x,slot j x)) = Law.unif (H × H) :=
  Chord.map_unif _ (fun x y => Prod.ext (Chord.slot_add i x y) (Chord.slot_add j x y))
    (pair_surjective i j hij)

theorem pair_prod_uniform (i j : Word d) (hij : i ≠ j) :
    (Law.unif (Params d H)).map (fun x => (slot i x,slot j x)) =
      (Law.unif H).prod (Law.unif H) := by
  rw [pair_uniform i j hij]
  ext ⟨x,y⟩
  rw [Law.prod_mass]
  simp [Law.unif,Fintype.card_prod]

theorem pair_gap_uniform (i j : Word d) (hij : i ≠ j) :
    (Law.unif (Params d H)).map (fun x => (slot i x,slot j x-slot i x)) =
      Law.unif (H × H) := by
  refine Chord.map_unif _ (fun x y => Prod.ext (Chord.slot_add i x y)
    (Chord.gap_add i j x y)) ?_
  rintro ⟨a,b⟩
  obtain ⟨x,hx⟩ := pair_surjective i j hij (a,b+a)
  change (slot i x,slot j x) = (a,b+a) at hx
  obtain ⟨hi,hj⟩ := Prod.mk.inj hx
  exact ⟨x,Prod.ext hi (by simp [hi,hj])⟩

theorem face_alt {V : Type} [AddCommGroup V] {f : Word d → V}
    (hd : k+1 ≤ d) (hf : low (k+1) f) : alt f = 0 := by
  rw [← Completion.variation_univ]
  exact (Completion.low_iff.mp hf) _ (by simpa using hd)

variable {f : Word d → ℝ}

lemma signed_abs (f : Word d → ℝ) (i : Word d) :
    |((-1:ℤ)^i.card) • f i| = |f i| := by
  simp [zsmul_eq_mul,abs_mul,abs_pow]

theorem face_sum (hd : k+1 ≤ d) (hf : low (k+1) f) (i : Word d) :
    |f i| ≤ ∑ j ∈ univ.erase i, |f j| := by
  have he := face_alt hd hf
  unfold alt at he
  have hh := abs_sum_le_sum_abs (fun j : Word d => ((-1:ℤ)^j.card) • f j) (univ.erase i)
  rw [sum_erase_eq_sub (mem_univ i),he,zero_sub,abs_neg,signed_abs] at hh
  simpa only [signed_abs] using hh

theorem face_large_exact (hd : k+1 ≤ d) (hf : low (k+1) f) (i : Word d) :
    ∃ j : Word d, j ≠ i ∧ |f i| ≤ ((Fintype.card (Word d):ℝ) - 1) * |f j| := by
  have hc : 1 < Fintype.card (Word d) := by
    rw [Fintype.card_finset,Fintype.card_fin]
    exact one_lt_pow₀ (by decide) (by omega)
  have hn : (univ.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ (fun j => |f j|) hn
  have hl := (face_sum hd hf i).trans (sum_le_card_nsmul _ _ _ hmax)
  rw [nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Nat.cast_sub hc.le,Nat.cast_one] at hl
  exact ⟨j,(mem_erase.mp hj).1,hl⟩

theorem face_large (hd : k+1 ≤ d) (hf : low (k+1) f) (i : Word d) :
    ∃ j : Word d, j ≠ i ∧ |f i| ≤ (Fintype.card (Word d):ℝ) * |f j| := by
  obtain ⟨j,hj,he⟩ := face_large_exact hd hf i
  exact ⟨j,hj,he.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (abs_nonneg _))⟩

#print axioms pair_uniform
#print axioms pair_prod_uniform
#print axioms pair_gap_uniform
#print axioms face_alt
#print axioms face_sum
#print axioms face_large_exact
#print axioms face_large
end Cyclic.Orders.Near
