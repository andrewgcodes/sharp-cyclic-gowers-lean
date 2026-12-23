import OrdersShortRawCollect

/-! The chart is the identity plus corrections from strictly lower
weights. Each iteration fixes one more weight, so the same finite
algorithm works in every step, including step zero. -/
noncomputable section
namespace Cyclic.Orders.Nil.Raw
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d a n k : ℕ}
variable (R : Raw d) {x y : Vec d}

lemma cut_next (x : Vec d) (i : Fin d) :
    cut x (i.val+1) = cut x i.val + axis i (x i) := by
  funext j
  by_cases he : j = i
  · simp [he,cut]
  have hh : j.val ≠ i.val := fun h => he (Fin.ext h)
  have ht : j.val < i.val+1 ↔ j.val < i.val := by omega
  simp only [Pi.add_apply,cut,axis,if_neg he,add_zero,ht]

lemma collect_diff (h : R.Agree n x y) (m : ℕ) (j : Fin d) (hj : R.w j ≤ n) :
    R.collect x m j - R.collect y m j = cut x m j - cut y m j := by
  induction m generalizing j with
  | zero => simp [collect]
  | succ m ih =>
    by_cases hm : m < d
    · let i : Fin d := ⟨m,hm⟩
      have hc : R.Agree n (R.collect x m) (R.collect y m) := by
        intro l hl
        apply sub_eq_zero.mp
        rw [ih l hl.le]
        simp only [cut,h l hl,sub_self]
      have ha : R.Agree n (axis i (x i)) (axis i (y i)) := by
        intro l hl
        by_cases he : l = i
        · subst l
          rw [h i hl]
        simp [axis,he]
      have he := R.cross_congr (R.law j)
        (x := R.collect x m) (x' := R.collect y m)
        (y := axis i (x i)) (y' := axis i (y i))
        (fun l hl => hc l (hl.trans_le hj)) (fun l hl => ha l (hl.trans_le hj))
      change R.collect x (i.val+1) j - R.collect y (i.val+1) j =
        cut x (i.val+1) j - cut y (i.val+1) j
      rw [cut_next,cut_next,Pi.add_apply,Pi.add_apply]
      simp only [collect,dif_pos i.isLt]
      dsimp only [i] at he ⊢
      linarith only [he,ih j hj]
    · have he (z : Vec d) (a : ℕ) (ha : d ≤ a) : cut z a = z :=
        funext fun l => if_pos (l.isLt.trans_le ha)
      simp only [collect,dif_neg hm,he _ (m+1) (by omega)]
      simpa only [he _ m (by omega)] using ih j hj

lemma encode_diff (h : R.Agree n x y) (i : Fin d) (hi : R.w i ≤ n) :
    R.encode x i - R.encode y i = x i - y i := by
  simpa only [cut_full,encode] using R.collect_diff h d i hi

theorem encode_agree_iff (n : ℕ) (x y : Vec d) :
    R.Agree n (R.encode x) (R.encode y) ↔ R.Agree n x y := by
  constructor
  · intro h
    induction n with
    | zero => exact fun _ hi => by omega
    | succ n ih =>
      have ha := ih (fun i hi => h i (by omega))
      intro i hi
      exact sub_eq_zero.mp ((R.encode_diff ha i (by omega)).symm.trans (sub_eq_zero.mpr (h i hi)))
  · exact fun h i hi => sub_eq_zero.mp ((R.encode_diff h i hi.le).trans (sub_eq_zero.mpr (h i hi)))

theorem encode_injective : Function.Injective R.encode := by
  intro x y h
  have he := (R.encode_agree_iff (R.step+1) x y).mp (by rw [h]; exact fun _ _ => rfl)
  exact funext fun i => he i (Nat.lt_succ_of_le (R.degree i))

lemma iterate_agree (z : Vec d) (m : ℕ) : R.Agree (m+1) (R.encode (R.iterate z m)) z := by
  induction m with
  | zero => exact fun i hi => ((R.positive i).not_gt hi).elim
  | succ m ih =>
    have he : R.Agree (m+1) (R.iterate z (m+1)) (R.iterate z m) := by
      intro i hi
      rw [iterate,Pi.add_apply,Pi.sub_apply,ih i hi,sub_self,add_zero]
    intro j hj
    have hh := R.encode_diff he j (by omega)
    rw [iterate,Pi.add_apply,Pi.sub_apply] at hh
    change R.encode (R.iterate z m + (z - R.encode (R.iterate z m))) j = z j
    linarith only [hh]

@[simp] theorem encode_decode (z : Vec d) : R.encode (R.decode z) = z :=
  funext fun i => R.iterate_agree z R.step i (Nat.lt_succ_of_le (R.degree i))

@[simp] theorem decode_encode (z : Vec d) : R.decode (R.encode z) = z :=
  R.encode_injective (R.encode_decode _)

@[simp] theorem decode_zero : R.decode 0 = 0 := R.encode_injective (by simp)
@[simp] theorem decode_axis (i : Fin d) (t : ℝ) : R.decode (axis i t) = axis i t :=
  R.encode_injective (by simp)

lemma decode_diff (h : R.Agree n x y) (i : Fin d) (hi : R.w i ≤ n) :
    R.decode x i - R.decode y i = x i - y i := by
  have h' : R.Agree n (R.decode x) (R.decode y) := (R.encode_agree_iff _ _ _).mp (by simpa)
  simpa only [encode_decode] using (R.encode_diff h' i hi).symm

lemma encode_level (hx : R.level n x) : R.level n (R.encode x) := by
  have he := (R.encode_agree_iff n x 0).mpr hx
  rw [R.encode_zero] at he
  exact he

lemma decode_level (hx : R.level n x) : R.level n (R.decode x) := by
  apply (R.encode_agree_iff n (R.decode x) 0).mp
  rw [R.encode_decode,R.encode_zero]
  exact hx

lemma encode_level_iff (n : ℕ) (x : Vec d) : R.level n (R.encode x) ↔ R.level n x :=
  ⟨fun hx => by simpa only [R.decode_encode] using R.decode_level hx, R.encode_level⟩

lemma decode_level_iff (n : ℕ) (x : Vec d) : R.level n (R.decode x) ↔ R.level n x :=
  ⟨fun hx => by simpa only [R.encode_decode] using R.encode_level hx, R.decode_level⟩

lemma decode_integral (hx : integral x) : integral (R.decode x) := by
  suffices ∀ n, integral (R.iterate x n) from this R.step
  intro n
  induction n with
  | zero => exact integral_zero
  | succ n ih =>
    rw [iterate,← sub_neg_eq_add,neg_sub]
    exact ih.sub ((R.encode_integral ih).sub hx)

lemma encode_integral_iff (x : Vec d) : integral (R.encode x) ↔ integral x :=
  ⟨fun h => by simpa only [R.decode_encode] using R.decode_integral h,R.encode_integral⟩

lemma decode_integral_iff (x : Vec d) : integral (R.decode x) ↔ integral x :=
  ⟨fun h => by simpa only [R.encode_decode] using R.encode_integral h,R.decode_integral⟩

#print axioms encode_diff
#print axioms encode_decode
#print axioms decode_level_iff
#print axioms decode_integral_iff
end Cyclic.Orders.Nil.Raw
end
