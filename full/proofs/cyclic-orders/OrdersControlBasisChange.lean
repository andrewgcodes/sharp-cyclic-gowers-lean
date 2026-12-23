import OrdersControlBasisBlock

/-!
# Ordered coordinates along an integral change of basis

The columns specify group elements. Each new coordinate runs along the
one-parameter subgroup whose unit element is the corresponding column.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sharp.Vertical (pairing integral_sum integral_unit)
open Sharp.Balance (Word)
set_option autoImplicit false
variable {d : ℕ} {G : Model d}

structure BasisChange (G : Model d) where
  B : Vec d ≃ₗ[ℝ] Vec d
  direct : Block G B.toLinearMap
  inverse : Block G B.symm.toLinearMap

def trunc (x : Vec d) (m : ℕ) : Vec d := fun i => if i.val < m then x i else 0

@[simp] lemma trunc_zero (x : Vec d) : trunc x 0 = 0 := by funext i;simp [trunc]
@[simp] lemma trunc_all (x : Vec d) : trunc x d = x := by funext i;simp [trunc]
lemma trunc_succ (x : Vec d) (m : ℕ) (h : m < d) :
    trunc x (m+1) = trunc x m + x ⟨m,h⟩ • axis ⟨m,h⟩ 1 := by
  funext i
  by_cases e : i = ⟨m,h⟩
  · subst i;simp [trunc]
  simp only [trunc,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis,if_neg e,mul_zero,add_zero]
  simp only [show i.val < m + 1 ↔ i.val < m by have : i.val ≠ m := fun t => e (Fin.ext t);omega]

lemma trunc_over (x : Vec d) (m : ℕ) (h : d ≤ m) : trunc x m = x := by
  funext i; exact if_pos (i.isLt.trans_le h)

namespace BasisChange
variable (F : BasisChange G)

def col (i : Fin d) := F.B (axis i 1)
def line (i : Fin d) (t : ℝ) := G.exp (t • G.log (F.col i))

lemma col_int (i : Fin d) : integral (F.col i) := F.direct.1 _ (integral_unit _)
lemma col_level (i : Fin d) : G.level (G.w i) (F.col i) := F.direct.level (G.axis_level i _)

@[simp] lemma line_zero (i : Fin d) : F.line i 0 = 0 := by simp [line]
lemma line_add (i : Fin d) (s t : ℝ) : F.line i (s+t) = G.mul (F.line i s) (F.line i t) :=
  G.exp_line _ _ _
lemma line_integral (i : Fin d) (n : ℤ) : integral (F.line i n) := by
  cases n with
  | ofNat n =>
    simp only [line,Int.ofNat_eq_natCast,Int.cast_natCast,Model.exp_nat,Model.exp_log]
    exact G.pow_integral (F.col_int i) _
  | negSucc n =>
    rw [Int.cast_negSucc,line,neg_smul,G.exp_neg,G.exp_nat,G.exp_log]
    exact G.inv_integral (G.pow_integral (F.col_int i) _)

lemma line_low (i : Fin d) (s : ℝ) (j : Fin d) (hj : G.w j ≤ G.w i) :
    F.line i s j = s * F.col i j := by
  have hl : G.level (G.w i) (G.log (F.col i)) :=
    (G.exp_level _ _).mp (by rw [G.exp_log];exact F.col_level i)
  have ht : G.level (G.w i) (F.line i s) :=
    (G.exp_level _ _).mpr (fun a ha => by simp [hl a ha])
  have h₁ := G.log_diff (x := F.col i) (y := 0) (F.col_level i) j hj
  have h₂ := G.log_diff (x := F.line i s) (y := 0) ht j hj
  simp only [G.log_zero,Pi.zero_apply,sub_zero] at h₁ h₂
  rw [← h₂,line,G.log_exp,Pi.smul_apply,smul_eq_mul,h₁]

def chunk (x : Vec d) : ℕ → Vec d
  | 0 => 0
  | n+1 => if h : n < d then G.mul (chunk x n) (F.line ⟨n,h⟩ (x ⟨n,h⟩)) else chunk x n

def encode (x : Vec d) := F.chunk x d

lemma prefix_zero (m : ℕ) : F.chunk 0 m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [chunk,ih]

@[simp] lemma encode_zero : F.encode 0 = 0 := F.prefix_zero _

lemma prefix_clear (x : Vec d) (m : ℕ) (h : ∀ j : Fin d, j.val < m → x j = 0) :
    F.chunk x m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chunk,ih (fun j hj => h j (by omega))]
    split
    next hm => simp [h ⟨m,hm⟩ (by simp)]
    rfl

lemma encode_ordered (x y : Vec d) (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) :
    G.mul (F.encode x) (F.encode y) = F.encode (x+y) := by
  suffices ∀ m, G.mul (F.chunk x m) (F.chunk y m) = F.chunk (x+y) m from this d
  intro m
  induction m with
  | zero => exact G.zero_mul 0
  | succ m ih =>
    simp only [chunk]
    split
    next hm =>
      let i : Fin d := ⟨m,hm⟩
      by_cases hx : x i = 0
      · unfold i at hx; simp only [Pi.add_apply,hx,F.line_zero,G.mul_zero,zero_add,← G.assoc,ih]
      have hy : F.chunk y m = 0 := F.prefix_clear _ _ fun j hj =>
        Classical.byContradiction fun hn => (not_le_of_gt (show j < i from hj)) (h i j hx hn)
      rw [hy,G.zero_mul,Pi.add_apply,F.line_add,← ih,hy,G.mul_zero,G.assoc]
    exact ih

lemma encode_integral {x : Vec d} (hx : integral x) : integral (F.encode x) := by
  suffices ∀ m, integral (F.chunk x m) from this d
  intro m
  induction m with
  | zero => exact integral_zero
  | succ m ih =>
    rw [chunk]
    split
    next hm =>
      obtain ⟨n,hn⟩ := hx ⟨m,hm⟩
      rw [hn]
      exact G.mul_integral ih (F.line_integral _ _)
    exact ih

lemma encode_word {p : Vec d → Vec d → Vec d} (hp : G.WMap G.w p) :
    G.WMap G.w (fun x y => F.encode (p x y)) := by
  suffices ∀ m, G.WMap G.w (fun x y => F.chunk (p x y) m) from this d
  intro m
  induction m with
  | zero => exact .zero
  | succ m ih =>
    by_cases hm : m < d
    · simp only [chunk,dif_pos hm]
      exact ih.prod (realPower hp (i := ⟨m,hm⟩) (F.col_int _) (F.col_level _))
    simpa only [chunk,dif_neg hm] using ih

lemma encode_continuous : Continuous F.encode := by
  suffices ∀ m, Continuous (fun x => F.chunk x m) from this d
  intro m
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    by_cases hm : m < d
    · simp only [chunk,dif_pos hm,line]
      exact G.smooth_mul.continuous.comp (ih.prodMk
        (G.smooth_exp.continuous.comp ((continuous_apply _).smul continuous_const)))
    simpa only [chunk,dif_neg hm] using ih

#print axioms encode_ordered
#print axioms encode_integral
#print axioms encode_word
end BasisChange
end Cyclic.Orders.Nil.Balance
