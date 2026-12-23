import OrdersShortRawDefs

/-! Collecting the original axes in order. The mixed-term law gives
the identity, triangularity by weight, and preservation of agreement
through every lower level. -/
noncomputable section
namespace Cyclic.Orders.Nil.Raw
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d a n k : ℕ}
variable (R : Raw d) {x y : Vec d}

lemma level_one (x : Vec d) : R.level 1 x := fun i hi => ((R.positive i).not_gt hi).elim
lemma level_zero (n : ℕ) : R.level n 0 := fun _ _ => rfl

lemma cross_vanish {f} (hf : Cross R.w n f) {a b : ℕ} (hx : R.level a x)
    (hy : R.level b y) (h : n < a + b) : f x y = 0 := by
  induction hf with
  | zero => rfl
  | pair i j =>
    by_cases hi : R.w i < a
    · simp [hx i hi]
    simp [hy j (by omega)]
  | left _ _ ih | right _ _ ih => simp [ih (by omega)]
  | scale _ _ ih => simp [ih h]
  | add _ _ ih ig => simp [ih h,ig h]
  | mono _ _ ih => exact ih (by omega)

lemma cross_congr {f} (hf : Cross R.w n f) {x' y' : Vec d}
    (hx : R.Agree n x x') (hy : R.Agree n y y') : f x y = f x' y' := by
  induction hf with
  | zero => rfl
  | pair i j =>
    simp only [hx i (by have := R.positive j; omega),hy j (by have := R.positive i; omega)]
  | @left k f i hf ih | @right k f i hf ih =>
    by_cases hk : k = 0
    · simp [R.cross_vanish hf (R.level_one x) (R.level_one y) (by omega),
        R.cross_vanish hf (R.level_one x') (R.level_one y') (by omega)]
    first
    | exact congrArg₂ (· * ·) (hx i (by omega))
        (ih (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega)))
    | exact congrArg₂ (· * ·) (hy i (by omega))
        (ih (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega)))
  | scale _ _ ih => simp only [ih hx hy]
  | add _ _ ih ig => simp only [ih hx hy,ig hx hy]
  | mono h _ ih => exact ih (fun j hj => hx j (hj.trans_le h)) (fun j hj => hy j (hj.trans_le h))

lemma mul_low {a b : ℕ} (hx : R.level a x) (hy : R.level b y)
    (i : Fin d) (h : R.w i < a + b) : R.mul x y i = x i + y i :=
  sub_eq_zero.mp (R.cross_vanish (R.law i) hx hy h)

@[simp] lemma mul_zero (x : Vec d) : R.mul x 0 = x := by
  funext i
  rw [R.mul_low (R.level_one x) (R.level_zero (R.w i)) i (by omega),Pi.zero_apply,add_zero]

@[simp] lemma zero_mul (x : Vec d) : R.mul 0 x = x := by
  funext i
  rw [R.mul_low (R.level_zero (R.w i)) (R.level_one x) i (by omega),Pi.zero_apply,zero_add]

lemma axis_nil (i : Fin d) : axis i 0 = 0 := by funext j; simp [axis]

lemma collect_clear (x : Vec d) (m : ℕ) (h : ∀ j : Fin d, j.val < m → x j = 0) :
    R.collect x m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [collect,ih (fun j hj => h j (by omega))]
    split
    next hm => rw [h ⟨m,hm⟩ (by simp),R.zero_mul,axis_nil]
    rfl

@[simp] lemma encode_zero : R.encode 0 = 0 := R.collect_clear _ _ (fun _ _ => rfl)

lemma collect_axis (i : Fin d) (t : ℝ) (m : ℕ) :
    R.collect (axis i t) m = if i.val < m then axis i t else 0 := by
  induction m with
  | zero => simp [collect]
  | succ m ih =>
    rw [collect,ih]
    by_cases hm : m < d
    · rw [dif_pos hm]
      by_cases hi : i = ⟨m,hm⟩
      · subst i
        simp [R.zero_mul]
      have hn : i.val ≠ m := fun he => hi (Fin.ext he)
      have he : i.val < m+1 ↔ i.val < m := by omega
      rw [show axis i t ⟨m,hm⟩ = 0 from if_neg (Ne.symm hi),axis_nil,R.mul_zero]
      simp only [he]
    · rw [dif_neg hm,if_pos (by omega),if_pos (by omega)]

@[simp] lemma encode_axis (i : Fin d) (t : ℝ) : R.encode (axis i t) = axis i t := by
  rw [encode,R.collect_axis,if_pos i.isLt]

lemma encode_ordered (x y : Vec d) (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) :
    R.mul (R.encode x) (R.encode y) = R.encode (x+y) := by
  suffices ∀ m, R.mul (R.collect x m) (R.collect y m) = R.collect (x+y) m from this d
  intro m
  induction m with
  | zero => exact R.zero_mul 0
  | succ m ih =>
    simp only [collect]
    split
    next hm =>
      let i : Fin d := ⟨m,hm⟩
      by_cases hx : x i = 0
      · unfold i at hx
        simp only [Pi.add_apply,hx,axis_nil,R.mul_zero,zero_add,← R.assoc,ih]
      have hy : R.collect y m = 0 := R.collect_clear _ _ fun j hj =>
        Classical.byContradiction fun hn => (not_le_of_gt (show j < i from hj)) (h i j hx hn)
      rw [hy,R.zero_mul,Pi.add_apply,← R.axis_add,← ih,hy,R.mul_zero,R.assoc]
    exact ih

lemma encode_integral (hx : integral x) : integral (R.encode x) := by
  suffices ∀ m, integral (R.collect x m) from this d
  intro m
  induction m with
  | zero => exact integral_zero
  | succ m ih =>
    rw [collect]
    split
    next hm =>
      obtain ⟨n,hn⟩ := hx ⟨m,hm⟩
      rw [hn]
      exact R.mul_integral ih (axis_int _ _)
    exact ih

#print axioms encode_axis
#print axioms encode_ordered
#print axioms encode_integral
end Cyclic.Orders.Nil.Raw
end
