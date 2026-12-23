import SharpCoordSparseComm
import CoordResolutionHeight

/-! Both height bounds. The unit commutators have coordinates in {-1,0,1}.
Only the derivative of a diagonal binomial may introduce a denominator two. -/
noncomputable section
namespace Cyclic.Sharp.Sparse.Shift
open Coord Finset
open Coord.Resolution (ev dot quad)
set_option autoImplicit false

section Scalar
variable {n : ℕ} {G : Model n} {i j k : Fin n}

def Fine (G : Model n) (i j k : Fin n) : Prop :=
  |G.comm (axis i 1) (axis j 1) k| ≤ 1 ∧ Model.RatHeight 2 (G.bracket i j k)

lemma comm_swap (G : Model n) (x y : Vec n) : G.comm y x = -G.comm x y := by
  have hc (z w : Vec n) : G.level 2 (G.comm z w) :=
    G.level_comm (G.level_one z) (G.level_one w)
  have he : G.comm y x = G.inv (G.comm x y) := by
    rw [Model.comm,Model.comm,G.inv_prod (G.mul x y) (G.inv (G.mul y x)),G.inv_inv]
  have hh : G.mul (G.comm y x) (G.comm x y) = 0 := by rw [he,G.inv_mul]
  ext u
  have e := G.mul_low (hc y x) (hc x y) u (Nat.lt_succ_of_le (G.degree u))
  rw [hh] at e
  exact eq_neg_of_add_eq_zero_left e.symm

lemma Fine.swap (h : Fine G i j k) : Fine G j i k := by
  constructor
  · rw [comm_swap,Pi.neg_apply,abs_neg]; exact h.1
  have he : G.bracket j i k = -G.bracket i j k := by
    rw [G.bracket_formula,G.bracket_formula,neg_sub]
  rw [he]
  exact Resolution.rat_neg h.2

lemma fine_zero (h : ∀ x y, G.comm (axis i x) (axis j y) k = 0) :
    Fine G i j k := ⟨by simp [h],(Resolution.safe_zero h).2⟩

lemma fine_pair (h : ∀ x y, G.comm (axis i x) (axis j y) k = x*y) :
    Fine G i j k :=
  ⟨by simp [h],(Resolution.safe_pair (g := G) (i := i) (j := j) (l := k)
    (fun x y => (h x y).trans (mul_comm _ _))).2⟩

lemma fine_neg (h : ∀ x y, G.comm (axis i x) (axis j y) k = -(y*x)) : Fine G i j k := by
  apply Fine.swap
  apply fine_pair
  intro x y
  rw [comm_swap,Pi.neg_apply,h,neg_neg]

lemma fine_binom (h : ∀ x y, G.comm (axis i x) (axis j y) k = y * ((-x)*(-x-1)/2)) :
    Fine G i j k := by
  refine ⟨by norm_num [h],1/2,?_,by decide +kernel,by decide +kernel⟩
  have h1 (a : ℝ) : deriv (fun y => y*a) 0 = a := by simp
  have h2 : deriv (fun x : ℝ => (-x)*(-x-1)/2) 0 = 1/2 := by
    have hu := (hasDerivAt_id' (0:ℝ)).neg
    have he := ((hu.mul (hu.sub_const 1)).div_const 2).deriv
    simpa only [Pi.mul_def,Pi.neg_apply,mul_one,mul_zero,neg_zero,zero_sub,
      neg_mul_neg,one_mul,zero_mul,add_zero] using he
  simp only [Model.bracket,h,h1,h2]
  norm_num
end Scalar

variable {ι κ : Type} {t : ι → ℕ} {r : ℕ} [DecidableEq ι] [Fintype ι] [Fintype κ]
  (τ : ι)

lemma heis_unit (a b : Slot κ t r) (i : ι) :
    (∀ x y : ℝ, heis (unit τ a x) (unit τ b y) i = 0) ∨
    (∀ x y : ℝ, heis (unit τ a x) (unit τ b y) i = x*y) := by
  have he (x y : ℝ) (j : Fin (t i)) :
      (unit τ a x).p.tcoord i j * (unit τ b y).p.s i j =
        if key τ (.tc i j : Slot κ t r) = key τ a ∧ key τ (.s i j : Slot κ t r) = key τ b
        then x*y else 0 := by
    change get (unit τ a x) (.tc i j) * get (unit τ b y) (.s i j) = _
    rw [unit_get,unit_get]
    split_ifs <;> simp_all
  by_cases h : ∃ j : Fin (t i),
      key τ (.tc i j : Slot κ t r) = key τ a ∧ key τ (.s i j : Slot κ t r) = key τ b
  · obtain ⟨j,hj⟩ := h
    right
    intro x y
    unfold heis
    rw [sum_eq_single j]
    · rw [he,if_pos hj]
    · intro l _ hne
      rw [he,if_neg]
      intro hl
      have hkey := hl.1.trans hj.1.symm
      simp [key,hne] at hkey
    · simp
  left
  intro x y
  exact sum_eq_zero (fun j _ => (he x y j).trans (if_neg (fun hj => h ⟨_,hj⟩)))

lemma fine_vertical {a b : Slot κ t r} (ha : 0 < priority τ a) (hb : 0 < priority τ b)
    (c : Slot κ t r) : Fine (model κ t r τ) (key τ a) (key τ b) (key τ c) := by
  have he (x y : ℝ) := unit_comm τ a b c x y
  simp only [comm_vertical τ (unit_other τ ha _) (unit_other τ hb _)] at he
  cases c with
  | v i =>
    simp only [get,central] at he
    rcases heis_unit τ a b i with h1|h1 <;> rcases heis_unit τ b a i with h2|h2
    · apply fine_zero
      intro x y; rw [he,h1,h2,sub_self]
    · apply fine_neg
      intro x y; rw [he,h1,h2,zero_sub]
    · apply fine_pair
      intro x y; rw [he,h1,h2,sub_zero]
    · apply fine_zero
      intro x y; rw [he,h1,h2,mul_comm x,sub_self]
  | _ => exact fine_zero he

lemma fine_times (j l : Fin r) (c : Slot κ t r) :
    Fine (model κ t r τ) (key τ (.time j : Slot κ t r)) (key τ (.time l : Slot κ t r))
      (key τ c) := by
  apply fine_zero
  intro x y
  have he : (model κ t r τ).mul (axis (key τ (.time j : Slot κ t r)) x)
      (axis (key τ (.time l : Slot κ t r)) y) =
      (model κ t r τ).mul (axis (key τ (.time l : Slot κ t r)) y)
        (axis (key τ (.time j : Slot κ t r)) x) := by
    apply read_inj τ
    rw [read_mul,read_mul]
    change op τ (unit τ _ _) (unit τ _ _) = op τ (unit τ _ _) (unit τ _ _)
    rw [unit_time,unit_time,op_translation,op_translation,add_comm]
  rw [Model.comm,he,Model.mul_inv]; rfl

lemma matrix_unit (a : Slot κ t r) (i : ι) (q : Sym2 (Fin r)) (y : ℝ) :
    matrix τ (unit τ a y) i q =
      if i = τ ∧ key τ (.quad q : Slot κ t r) = key τ a then y else 0 := by
  by_cases e : i = τ
  · subst i
    simpa only [matrix_top,true_and] using! unit_get τ a (.quad q) y
  simp [matrix_other τ _ e,e]

lemma fine_mixed (j : Fin r) {b : Slot κ t r} (hb : 0 < priority τ b)
    (c : Slot κ t r) :
    Fine (model κ t r τ) (key τ (.time j : Slot κ t r)) (key τ b) (key τ c) := by
  have he (x y : ℝ) := unit_comm τ (.time j) b c x y
  simp only [unit_time,comm_time τ _ (unit_other τ hb _)] at he
  cases c with
  | aff i l =>
    simp only [get,central,Pi.neg_apply,Resolution.lin_axis,matrix_unit] at he
    by_cases h : i = τ ∧ key τ (.quad s(l,j) : Slot κ t r) = key τ b
    · simp only [if_pos h] at he
      exact fine_neg he
    simp only [if_neg h,zero_mul,neg_zero] at he
    exact fine_zero he
  | v i =>
    have hn (x : ℝ) : -axis j x = axis j (-x) := by
      ext k; by_cases h : k = j <;> simp [axis,h]
    have hB (y : ℝ) : (unit τ b y).B i j =
        if key τ (.aff i j : Slot κ t r) = key τ b then y else 0 := unit_get τ b (.aff i j) y
    simp only [get,central,ev,hn,Resolution.dot_axis,Resolution.quad_axis,
      matrix_unit,hB,zero_add] at he
    by_cases h : i = τ ∧ key τ (.quad s(j,j) : Slot κ t r) = key τ b
    · have hne : key τ (.aff i j : Slot κ t r) ≠ key τ b := by
        rw [← h.2]; simp [key]
      simp only [if_pos h,if_neg hne,zero_mul,zero_add] at he
      exact fine_binom he
    simp only [if_neg h,zero_mul,add_zero] at he
    by_cases e : key τ (.aff i j : Slot κ t r) = key τ b
    · simp only [if_pos e,mul_neg] at he
      exact fine_neg he
    simp only [if_neg e,zero_mul] at he
    exact fine_zero he
  | _ => exact fine_zero he

lemma fine_slot (a b c : Slot κ t r) :
    Fine (model κ t r τ) (key τ a) (key τ b) (key τ c) := by
  have h (s : Slot κ t r) : 0 < priority τ s ∨ ∃ j, s = .time j := by
    cases s with
    | time j => exact Or.inr ⟨j,rfl⟩
    | v i | aff i _ => left; by_cases he : i = τ <;> simp [priority,he]
    | _ => left; simp [priority]
  rcases h a with ha|⟨i,rfl⟩ <;> rcases h b with hb|⟨j,rfl⟩
  · exact fine_vertical τ ha hb c
  · exact (fine_mixed τ j ha c).swap
  · exact fine_mixed τ i hb c
  · exact fine_times τ i j c

theorem sharp_heights (κ : Type) [Fintype κ] (t : ι → ℕ) (r : ℕ) (τ : ι) :
    (model κ t r τ).Rationality 2 ∧ (model κ t r τ).PresentationHeight 1 := by
  have hs : ∀ i j k, Fine (model κ t r τ) i j k :=
    keys τ (κ := κ) (t := t) (r := r) fun a =>
      keys τ (κ := κ) (t := t) (r := r) fun b =>
        keys τ (κ := κ) (t := t) (r := r) fun c => fine_slot τ a b c
  exact ⟨fun i j k => (hs i j k).2,fun i j k => by simpa using (hs i j k).1⟩

theorem heights (κ : Type) [Fintype κ] (t : ι → ℕ) (r : ℕ) (τ : ι) :
    (model κ t r τ).Rationality 2 ∧ (model κ t r τ).PresentationHeight 2 := by
  obtain ⟨hr,hp⟩ := sharp_heights κ t r τ
  exact ⟨hr,fun i j k => (hp i j k).trans (by norm_num)⟩

#print axioms fine_mixed
#print axioms sharp_heights
#print axioms heights
end Cyclic.Sharp.Sparse.Shift
