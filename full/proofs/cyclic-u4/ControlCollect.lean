import CoordTarget

/-!
# Collecting products of at most three generators

Right multiplication by a vector of weight at least two is translation.
Moving such a vector past a generator on the right costs a linear map,
whose entries are bounded by the unit commutators. These are the only
estimates needed for collecting the short words used in polarization.
-/

noncomputable section
namespace Cyclic.Control
open Coord Finset
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def e (i : Fin d) := axis i 1

def err (x y : Vec d) := G.mul x y - (x + y)

lemma err_high (x y : Vec d) : G.level 2 (err G x y) := by
  intro i hi
  exact sub_eq_zero.mpr (G.mul_low (G.level_one x) (G.level_one y) i hi)

lemma err_law (i : Fin d) : Cross G.w (G.w i) (fun x y => err G x y i) := G.law i

lemma mul_high (x : Vec d) {h : Vec d} (hh : G.level 2 h) :
    G.mul x h = x + h := by
  let a : Vec d := fun i => if G.w i < 2 then x i else 0
  let b := x - a
  have hb : G.level 2 b := by
    intro i hi
    simp only [b,a,Pi.sub_apply,if_pos hi,sub_self]
  have ha (y : Vec d) (hy : G.level 2 y) : G.mul a y = a + y := by
    apply G.ordered
    intro i j hi hj
    by_contra! lt
    have : G.w i < 2 := by
      by_contra h'
      exact hi (if_neg h')
    exact hj (hy j ((G.sorted lt.le).trans_lt this))
  have hbh : G.mul b h = b + h := by
    ext i
    exact G.mul_low hb hh i (Nat.lt_succ_of_le (G.degree i))
  have he : G.mul a b = x := (ha b hb).trans (add_sub_cancel _ _)
  calc
    _ = G.mul (G.mul a b) h := by rw [he]
    _ = x + h := by
      rw [G.assoc, ha _ (G.level_mul hb hh), hbh, ← add_assoc, ← ha b hb, he]

lemma mul_add_high (x y : Vec d) {h : Vec d} (hh : G.level 2 h) :
    G.mul x (y + h) = G.mul x y + h := by
  rw [← mul_high G y hh, ← G.assoc, mul_high G _ hh]

lemma inv_eq (x : Vec d) : G.inv x = -x - err G x (-x) := by
  apply G.inv_unique
  have hn : G.level 2 (-err G x (-x)) := by
    intro i hi
    simp only [Pi.neg_apply, err_high G x (-x) i hi, neg_zero]
  rw [sub_eq_add_neg, mul_add_high G x (-x) hn]
  simp [err]

/-- A cross polynomial is linear in its left input on the second level. -/
lemma cross_high {n : ℕ} {f : Vec d → Vec d → ℝ} (hf : Cross G.w n f) (hn : n ≤ 3)
    {h : Vec d} (hh : G.level 2 h) (y : Vec d) :
    f h y = ∑ i, h i * f (e i) y := by
  have low {k g} (hg : Cross G.w k g) (hk : k ≤ 2) {z : Vec d} (hz : G.level 2 z) :
      g z y = 0 := G.cross_vanish hg hz (G.level_one y) (by omega)
  induction hf with
  | zero => simp
  | pair i j =>
    simp [e,axis,ite_mul,mul_ite]
  | @left k f i hf _ | @right k f i hf _ =>
    have hk : k ≤ 2 := by have := G.positive i; omega
    simp only [low hf hk hh,mul_zero]
    symm
    apply sum_eq_zero
    intro j _
    by_cases hj : G.w j < 2
    · rw [hh j hj, zero_mul]
    have hje : G.level 2 (e j) := G.level_mono (by omega) (G.axis_level j 1)
    simp only [low hf hk hje,mul_zero]
  | scale q _ ih =>
    simp only [ih hn, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  | add _ _ ih ig => simp only [mul_add, sum_add_distrib, ih hn, ig hn]
  | mono h _ ih => exact ih (h.trans hn)

lemma err_eq_comm {h : Vec d} (hh : G.level 2 h) (y : Vec d) :
    err G h y = G.comm h y := by
  have hc := G.level_comm hh (G.level_one y)
  have he : G.mul (G.comm h y) (G.mul y h) = G.mul h y := by simp [Model.comm]
  have hs : G.mul (G.comm h y) (G.mul y h) = G.comm h y + G.mul y h := by
    ext i
    exact G.mul_low hc (G.level_one _) i (Nat.lt_succ_of_le (G.degree i))
  rw [hs, mul_high G y hh, add_comm y h] at he
  exact sub_eq_iff_eq_add.mpr he.symm

lemma norm_sum_fin {E : Type} [SeminormedAddCommGroup E] {f : Fin d → E}
    {A : ℝ} (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖∑ i, f i‖ ≤ (d : ℝ) * A := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_card_nsmul univ (fun i => ‖f i‖) A (fun i _ => hf i)

/-- The displacement after moving a level two factor past one letter. -/
def shift (h : Vec d) (j : Fin d) := h + err G h (e j)

lemma shift_high {h : Vec d} (hh : G.level 2 h) (j : Fin d) :
    G.level 2 (shift G h j) := by
  intro i hi
  simp only [shift,Pi.add_apply,hh i hi,err_high G _ _ i hi,add_zero]

lemma mul_shift (x : Vec d) {h : Vec d} (hh : G.level 2 h) (j : Fin d) :
    G.mul (x + h) (e j) = G.mul x (e j) + shift G h j := by
  have he : G.mul h (e j) = e j + shift G h j := by
    unfold shift err
    abel
  rw [← mul_high G x hh, G.assoc, he, mul_add_high G _ _ (shift_high G hh j)]

variable {M : ℕ} {D : ℝ}

structure Bound (G : Model d) (D : ℝ) : Prop where
  two : 2 ≤ D
  dim : (d : ℝ) ≤ D
  comm : ∀ i j, ‖G.comm (e i) (e j)‖ ≤ D

variable {G}

lemma bound_of_height (hM : 1 ≤ M) (hp : G.PresentationHeight M) :
    Bound G (1 + (d : ℝ) + (M : ℝ)) := by
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) d],by linarith,?_⟩
  intro i j
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  rw [Real.norm_eq_abs]
  exact (hp i j k).trans (by linarith [Nat.cast_nonneg (α := ℝ) d])

namespace Bound
variable (B : Bound G D)
include B

lemma one : 1 ≤ D := by linarith [B.two]
lemma nonneg : 0 ≤ D := by linarith [B.two]

lemma norm_shift {h : Vec d} (hh : G.level 2 h) (j : Fin d) :
    ‖shift G h j‖ ≤ D ^ 3 * ‖h‖ := by
  have hD := B.nonneg
  have he : err G h (e j) = ∑ i, h i • err G (e i) (e j) := by
    ext k
    rw [Finset.sum_apply]
    exact cross_high G (err_law G k) (G.degree k) hh (e j)
  have hco : ‖err G h (e j)‖ ≤ (d : ℝ) * (‖h‖ * D) := by
    rw [he]
    apply norm_sum_fin
    intro i
    by_cases hi : G.w i < 2
    · rw [hh i hi, zero_smul, norm_zero]
      positivity
    have hv : G.level 2 (e i) := G.level_mono (by omega) (G.axis_level i 1)
    rw [norm_smul, err_eq_comm G hv]
    exact mul_le_mul (norm_le_pi_norm _ _) (B.comm i j) (norm_nonneg _) (norm_nonneg _)
  have hs : 1 + (d : ℝ) * D ≤ D ^ 3 := by
    have h2 := one_le_pow₀ B.one (n := 2)
    have h3 := mul_le_mul_of_nonneg_right B.two (sq_nonneg D)
    nlinarith [mul_le_mul_of_nonneg_right B.dim hD]
  calc
    _ ≤ ‖h‖ + ‖err G h (e j)‖ := norm_add_le _ _
    _ ≤ ‖h‖ + d * (‖h‖ * D) := add_le_add_right hco _
    _ = (1 + d * D) * ‖h‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)

end Bound

#print axioms inv_eq
#print axioms Bound.norm_shift
end Cyclic.Control
