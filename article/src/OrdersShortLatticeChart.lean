import OrdersShortLatticePivot

/-! The ordered product of primitive lattice directions is triangular
with a positive diagonal. No linear closure of the lattice is assumed. -/
noncomputable section
namespace Cyclic.Orders.Nil.LatticeChart
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d n : ℕ} {G : LogGroup d} {L : Set (Vec d)}

structure Frame (G : LogGroup d) (L : Set (Vec d)) where
  lat : Lat G L
  col : Fin d → Vec d
  mem : ∀ i, col i ∈ L
  lower : ∀ i, Before i (col i) 0
  positive : ∀ i, 0 < col i i
  divides : ∀ i z, z ∈ L → Before i z 0 → ∃ n : ℤ, z i = n * col i i

def frame (h : Lat G L) : Frame G L :=
  { lat := h
    col := fun i => (tail_generator h i).choose
    mem := fun i => (tail_generator h i).choose_spec.1
    lower := fun i => (tail_generator h i).choose_spec.2.1
    positive := fun i => (tail_generator h i).choose_spec.2.2.1
    divides := fun i => (tail_generator h i).choose_spec.2.2.2 }

namespace Frame
variable (F : Frame G L) {x y : Vec d} {i : Fin d}

def collect (x : Vec d) : ℕ → Vec d
  | 0 => 0
  | n+1 => if h : n < d then G.mul (collect x n) (x ⟨n,h⟩ • F.col ⟨n,h⟩) else collect x n

def encode (x : Vec d) := F.collect x d

lemma col_rat (i : Fin d) : rationalPoint (F.col i) := lat_rat F.lat (F.mem i)

lemma clear (x : Vec d) (n : ℕ) (h : ∀ i : Fin d, i.val < n → x i = 0) :
    F.collect x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [collect,ih (fun i hi => h i (by omega))]
    split
    next hn => rw [h ⟨n,hn⟩ (by simp),zero_smul,id_left]
    rfl

@[simp] lemma encode_zero : F.encode 0 = 0 := F.clear _ _ (fun _ _ => rfl)

lemma ordered (x y : Vec d) (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) :
    G.mul (F.encode x) (F.encode y) = F.encode (x+y) := by
  suffices ∀ n, G.mul (F.collect x n) (F.collect y n) = F.collect (x+y) n from this d
  intro n
  induction n with
  | zero => exact id_left G 0
  | succ n ih =>
    simp only [collect]
    split
    next hn =>
      let i : Fin d := ⟨n,hn⟩
      by_cases hx : x i = 0
      · unfold i at hx
        simp only [Pi.add_apply,hx,zero_smul,id_right,zero_add,← G.assoc,ih]
      have hy : F.collect y n = 0 := F.clear _ _ fun j hj =>
        Classical.byContradiction fun hne => (not_le_of_gt (show j < i from hj)) (h i j hx hne)
      rw [hy,id_left,Pi.add_apply,← G.line,← ih,hy,id_right,G.assoc]
    exact ih

lemma step_before (hx : Before i x y) (j : Fin d) :
    Before i (x j • F.col j) (y j • F.col j) := by
  intro l hl
  rcases lt_or_ge j i with h|h
  · rw [hx j h]
  rw [Pi.smul_apply,Pi.smul_apply,F.lower j l (hl.trans_le h),Pi.zero_apply,smul_zero,smul_zero]

lemma collect_before (hx : Before i x y) (n : ℕ) : Before i (F.collect x n) (F.collect y n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    simp only [collect]
    split
    · exact mul_before G ih (F.step_before hx _)
    exact ih

lemma encode_before (hx : Before i x y) : Before i (F.encode x) (F.encode y) :=
  F.collect_before hx d

lemma collect_diff (hx : Before i x y) (n : ℕ) :
    F.collect x n i - F.collect y n i = if i.val < n then (x i-y i)*F.col i i else 0 := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    by_cases hn : n < d
    · let j : Fin d := ⟨n,hn⟩
      simp only [collect,dif_pos hn]
      rw [mul_diff G (F.collect_before hx n) (F.step_before hx j),ih]
      rcases lt_trichotomy i j with h|h|h
      · have hi : i.val < n := h
        rw [if_pos hi,if_pos (by omega),Pi.smul_apply,Pi.smul_apply,F.lower j i h,
          Pi.zero_apply,smul_zero,smul_zero,sub_self,add_zero]
      · subst i
        simp only [j,lt_self_iff_false,if_false,Nat.lt_succ_self,if_true,zero_add,
          Pi.smul_apply,smul_eq_mul,sub_mul]
      · have hi : n < i.val := h
        rw [if_neg (by omega),if_neg (by omega),hx j h,sub_self,add_zero]
    · simp only [collect,dif_neg hn,ih,if_pos (by omega : i.val < n),if_pos (by omega : i.val < n+1)]

lemma encode_diff (hx : Before i x y) :
    F.encode x i - F.encode y i = (x i-y i)*F.col i i := by
  rw [encode,encode,F.collect_diff hx,if_pos i.isLt]

lemma reflect_eq (he : F.encode x = F.encode y) : x = y := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := F.encode_diff (i := i) (x := x) (y := y) ih
    rw [he,sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (F.positive i).ne')

lemma encode_mem (hx : integral x) : F.encode x ∈ L := by
  suffices ∀ n, F.collect x n ∈ L from this d
  intro n
  induction n with
  | zero => exact F.lat.zero
  | succ n ih =>
    rw [collect]
    split
    next hn =>
      obtain ⟨z,hz⟩ := hx ⟨n,hn⟩
      rw [hz]
      exact F.lat.mul ih (int_multiple F.lat (F.mem _) _)
    exact ih

lemma detect_mem (hx : F.encode x ∈ L) : integral x := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let y := cut x i.val
    have hy : integral y := by
      intro j
      by_cases h : j < i
      · exact (show y j = x j from if_pos h).symm ▸ ih j h
      · exact ⟨0,by rw [show y j = 0 from if_neg h,Int.cast_zero]⟩
    have he : Before i x y := fun j hj => (if_pos hj).symm
    let z := G.mul (-(F.encode y)) (F.encode x)
    have hz : z ∈ L := F.lat.mul (F.lat.neg (F.encode_mem hy)) hx
    have hneg : Before i (-(F.encode y)) (-(F.encode y)) := fun _ _ => rfl
    have h0 := mul_before G hneg (F.encode_before he)
    rw [left_inv] at h0
    obtain ⟨m,hm⟩ := F.divides i z hz h0
    have hv := mul_diff G hneg (F.encode_before he)
    rw [left_inv,Pi.zero_apply,sub_zero,sub_self,zero_add,F.encode_diff he,
      show y i = 0 from if_neg (lt_irrefl i.val),sub_zero] at hv
    exact ⟨m,mul_right_cancel₀ (F.positive i).ne' (hv.symm.trans hm)⟩

#print axioms encode_diff
#print axioms reflect_eq
#print axioms detect_mem
end Frame
end Cyclic.Orders.Nil.LatticeChart
end
