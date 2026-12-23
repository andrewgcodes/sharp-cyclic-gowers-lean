import OrdersControlNearFourPattern
import OrdersControlFlow

/-! The suspension acts on row polynomials by right multiplication.
A row of weight w can carry the indices 0 through 3-w. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
variable {ι : Type} (P : Pattern ι)

open Period
variable {m n k : ℕ}

lemma coeff_above {f : ℝ → ℝ} (hf : uni.deg k f) (hn : k < n) : coeff f n = 0 := by
  conv => lhs; arg 1; rw [← newton hf]
  unfold Period.curve
  rw [coeff_sum (fun (j : Fin (k+1)) t => coeff f j * bin j t)]
  exact Finset.sum_eq_zero fun j _ => by
    rw [coeff_mul,coeff_bin,if_neg (by omega),mul_zero]

lemma coeff_shift_high (r : ℝ) (n h : ℕ) (hh : n ≤ h) :
    coeff (fun z => bin n (z+r)) h = if n = h then 1 else 0 := by
  rcases hh.eq_or_lt with rfl|hlt
  · cases n with
    | zero => simp [coeff]
    | succ n =>
      have hz := degree_diff (bin_deg uni uni_id (n+1)) r
      have hc := coeff_above hz (Nat.lt_succ_self n)
      have hsub (f g : ℝ → ℝ) (j : ℕ) :
          coeff (fun t => f t - g t) j = coeff f j - coeff g j := by
        induction j generalizing f g with
        | zero => rfl
        | succ j ih =>
          rw [coeff,coeff,coeff,show delta (fun t => f t - g t) =
            (fun t => delta f t - delta g t) by funext; unfold delta;ring,ih]
      rw [hsub,sub_eq_zero] at hc
      exact hc.trans (coeff_bin _ _)
  rw [if_neg hlt.ne]
  exact coeff_above (degree_shift (bin_deg uni uni_id n) r) hlt

abbrev Family (ι : Type) (m : ℕ) := ℝ → Fin m → Matrix ι ι ℝ
def row (t : ℝ) (X : Family ι m) (q : Fin m) (u : Node P) (v : ι) (z : ℝ) :=
  bin u.2 (z+t) * X z q u.1 v
def lift (t : ℝ) (X : Family ι m) (q : Fin m) : Matrix (Node P) (Node P) ℝ :=
  Matrix.of fun u v => coeff (row P t X q u v.1) v.2

variable [DecidableEq ι]

structure At (n : ℕ) (t : ℝ) (X : Family ι m) : Prop where
  valid : ∀ z, P.Valid m (X z)
  clock : 1 < n → t = 0
  low : ∀ q i j, P.edge i j → P.wt i < P.wt j + n → ∀ z, X z q i j = 0
  degree : ∀ q i j, P.edge i j →
    uni.deg (P.wt i - P.wt j - n) (fun z => X z q i j)

variable {P} {t : ℝ} {X : Family ι m}

lemma At.diag (h : At P n t X) (z : ℝ) (q : Fin m) (i : ι) :
    X z q i i = 1 := by
  rw [(h.valid z).off q i i (fun e => P.ne e rfl),if_pos rfl]

lemma At.row_deg (h : At P n t X) (q : Fin m) (u : Node P) (v : ι) :
    uni.deg (3-P.wt v) (row P t X q u v) := by
  have hh : uni.deg u.2.val (fun z => bin u.2.val (z+t)) :=
    degree_shift (bin_deg uni uni_id u.2) t
  have := grade_le P u
  unfold grade at this
  by_cases he : P.edge u.1 v
  · exact uni.mono (by have := P.drop he; omega) (uni.mul hh (h.degree q _ _ he))
  have hh' (z) := (h.valid z).off q _ _ he
  by_cases hv : u.1 = v
  · unfold row
    simp only [hh',if_pos hv,mul_one]
    exact uni.mono (by rw [← hv];omega) hh
  unfold row
  simp only [hh',if_neg hv,mul_zero]
  exact uni.const _

lemma At.expand (h : At P n t X) (q : Fin m) (u : Node P) (v : ι) (z : ℝ) :
    (∑ j : Fin (4-P.wt v), lift P t X q u ⟨v,j⟩ * bin j z) = row P t X q u v z := by
  have H (a b : ℕ) (hab : a = b+1) {f : ℝ → ℝ} (hf : uni.deg b f) :
      (∑ j : Fin a, coeff f j * bin j z) = f z := by
    subst a
    exact congrFun (newton hf) z
  exact H _ _ (by have := P.bound v; omega) (h.row_deg q u v)

lemma At.recover (h : At P n t X) (q : Fin m) (u v : ι) (z : ℝ) :
    (∑ j : Fin (4-P.wt v), lift P t X q (origin P u) ⟨v,j⟩ * bin j z) = X z q u v := by
  rw [h.expand]
  simp [row,origin]

lemma At.time (h : At P n t X) (q : Fin m) (i : ι) (hi : P.wt i < 3) :
    lift P t X q (clockRow P i hi) (origin P i) = t := by
  change bin 1 (0+t) * X 0 q i i = t
  rw [h.diag,bin_one,mul_one,zero_add]

#print axioms At.expand
end Clock
end Cyclic.Orders.NearFour
end
