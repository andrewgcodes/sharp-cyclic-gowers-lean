import U3DenomDefs

/-! The digit budget uses only the product of the widths. Two extra
places in each coordinate allow a positive shift even at the endpoints. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.U3.Denom
open Cube (len)
open Predict (graph InBox)
set_option autoImplicit false

variable {n c d p r : ℕ} [NeZero p]


def places (n w : ℕ) := Nat.log (2^n) (1+w) + 2

theorem base_large (hn : 2 ≤ n) : 1 < (2:ℕ)^n :=
  one_lt_pow₀ (by decide) (by omega)

theorem place_width (hn : 2 ≤ n) (w : ℕ) : 2*w < (2^n)^places n w := by
  have hb := base_large hn
  have h := Nat.lt_pow_succ_log_self hb (1+w)
  rw [places,pow_succ _ (Nat.log _ _ + 1),mul_comm 2 w]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    ((show w < 1+w by omega).trans h) (by decide)) (Nat.mul_le_mul_left _ hb)

abbrev Pos (n : ℕ) (W : Fin r → ℕ) := Σ i, Fin (places n (W i))

def dim (n : ℕ) (W : Fin r → ℕ) := Fintype.card (Pos n W)

def position (n : ℕ) (W : Fin r → ℕ) : Fin (dim n W) ≃ Pos n W :=
  (Fintype.equivFin (Pos n W)).symm

theorem dim_le (hn : 2 ≤ n) (hr : r ≤ c*n) (W : Fin r → ℕ)
    (hw : (∏ i, (1+W i)) ≤ 2^(c*n^2)) : dim n W ≤ 3*(c*n) := by
  have h : ∑ i, Nat.log (2^n) (1+W i) ≤ c*n := by
    apply (Nat.pow_le_pow_iff_right (base_large hn)).mp
    rw [← prod_pow_eq_pow_sum]
    apply (prod_le_prod' (fun i _ => Nat.pow_log_le_self (2^n)
      (show 1+W i ≠ 0 by omega))).trans
    rw [← pow_mul, show n*(c*n) = c*n^2 by ring]
    exact hw
  have hd : dim n W = ∑ i, places n (W i) := by
    rw [dim,Fintype.card_sigma]
    exact sum_congr rfl (fun i _ => Fintype.card_fin _)
  rw [hd]
  simp only [Fintype.card_fin,places,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul]
  omega

theorem sum_position {X : Type} [AddCommMonoid X] (n : ℕ) (W : Fin r → ℕ)
    (f : Pos n W → X) :
    ∑ j, f (position n W j) = ∑ i, ∑ j, f ⟨i,j⟩ := by
  rw [(position n W).sum_comp f, Fintype.sum_sigma]

/-- A natural shift of the signed coordinate. The scaling p is one
for ordinary frequency sets. -/
def shifted (p w : ℕ) (x : ℤ) : ℕ := (x+(p:ℤ)*w).toNat

theorem shifted_cast {p w : ℕ} {x : ℤ} (hx : x.natAbs ≤ p*w) :
    (shifted p w x:ℤ) = x+(p:ℤ)*w := by
  apply Int.toNat_of_nonneg
  rw [← Nat.cast_mul]
  omega

theorem shifted_lt {p w : ℕ} {x : ℤ} (hp : 0 < p) (hn : 2 ≤ n) (hx : x.natAbs ≤ p*w) :
    shifted p w x / p < (2^n)^places n w := by
  rw [Nat.div_lt_iff_lt_mul hp]
  have hh : shifted p w x ≤ (2*w)*p := by
    have h := shifted_cast hx
    rw [← Nat.cast_mul] at h
    rw [show 2*w*p = 2*(p*w) by ring]
    omega
  exact hh.trans_lt (Nat.mul_lt_mul_of_pos_right (place_width hn w) hp)

def digit (b i x : ℕ) : ℤ := ((x / b^i % b : ℕ):ℤ)

theorem digit_bound (b : ℕ) (hb : 0 < b) (i x : ℕ) : (digit b i x).natAbs < b := by
  rw [digit,Int.natAbs_natCast]
  exact Nat.mod_lt _ hb

theorem digit_eq (b i x : ℕ) :
    digit b i x = (↑(x / b^i) : ℤ) - (b:ℤ) * ↑(x / b^(i+1)) := by
  have h := Nat.mod_add_div (x / b^i) b
  rw [Nat.div_div_eq_div_mul,← pow_succ] at h
  unfold digit
  exact eq_sub_of_add_eq (by exact_mod_cast h)

theorem digits_sum {b t x : ℕ} (h : x < b^t) :
    ∑ j : Fin t, (b:ℤ)^j.val * digit b j.val x = x := by
  let F := fun i : ℕ => (b:ℤ)^i * ↑(x / b^i)
  have he (i : ℕ) : (b:ℤ)^i * digit b i x = F i - F (i+1) := by
    unfold F
    rw [digit_eq,mul_sub,← mul_assoc,← pow_succ]
  rw [Fin.sum_univ_eq_sum_range (fun i => (b:ℤ)^i * digit b i x)]
  simp only [he,sum_range_sub']
  unfold F
  rw [Nat.div_eq_of_lt h]
  simp

def digits (n p : ℕ) (W : Fin r → ℕ) (x : Fin r → ℤ) (j : Fin (dim n W)) : ℤ :=
  let t := position n W j
  digit (2^n) t.2.val (shifted p (W t.1) (x t.1) / p)

theorem digits_bound (n p : ℕ) (W : Fin r → ℕ) (x : Fin r → ℤ) (j : Fin (dim n W)) :
    (digits n p W x j).natAbs ≤ 2^n :=
  (digit_bound _ (by positivity) _ _).le

#print axioms dim_le
#print axioms digits_sum

end Cyclic.U3.Denom
end
