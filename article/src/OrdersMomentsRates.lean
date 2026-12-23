import OrdersMomentsMain
import OrdersMomentsCircle

/-! Uniform polynomial bit bounds. The loss constants for exceptional
sets are chosen independently of the bit budget. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Moments
namespace MSize
variable {f g : ℕ → ℕ}

def Poly (f : ℕ → ℕ) := ∃ c : ℕ, ∀ L, 2 ≤ L → f L ≤ L^c

lemma const (m : ℕ) : Poly (fun _ => m) :=
  ⟨m,fun _ h => (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left h _)⟩

lemma linear : Poly (fun L => L) := ⟨1,by simp⟩

lemma Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun L => f L + g L) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max c b+1,fun L hL => ?_⟩
  rw [pow_succ]
  have hx := (hc L hL).trans (Nat.pow_le_pow_right (by omega) (le_max_left c b))
  have hy := (hb L hL).trans (Nat.pow_le_pow_right (by omega) (le_max_right c b))
  exact (Nat.add_le_add hx hy).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hL))

lemma Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun L => f L * g L) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨c+b,fun L hL => (Nat.mul_le_mul (hc L hL) (hb L hL)).trans_eq (pow_add _ _ _).symm⟩

lemma Poly.pow (hf : Poly f) (d : ℕ) : Poly (fun L => (f L)^d) := by
  obtain ⟨c,hc⟩ := hf
  exact ⟨c*d,fun L hL => (Nat.pow_le_pow_left (hc L hL) d).trans_eq (pow_mul _ _ _).symm⟩

lemma Poly.raise (hf : Poly f) (r : ℝ) :
    ∃ C : ℕ, 1 ≤ C ∧ r ≤ C ∧ ∀ L, 2 ≤ L → f L ≤ L^C := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨b,hb⟩ := exists_nat_ge r
  refine ⟨c+b+1,by omega,hb.trans (Nat.cast_le.mpr (by omega)),?_⟩
  exact fun L hL => (hc L hL).trans (Nat.pow_le_pow_right (by omega) (by omega))

def bits (e k L : ℕ) := 2*k + L + (L+e+2)^5 + L

lemma bits_poly (e k : ℕ) : Poly (bits e k) :=
  (((const (2*k)).add linear).add (((linear.add (const e)).add (const 2)).pow 5)).add linear

lemma row_bound (e L : ℕ) : rowBound e (2^L) ≤ 2^(L+e+2) := by
  unfold rowBound
  rw [pow_add,pow_add,mul_comm (2^L)]
  have h := Nat.le_mul_of_pos_left (2^L) (Nat.two_pow_pos e)
  omega

lemma lift_bound (e k : ℕ) {d L : ℕ} (hd : d ≤ L) :
    volume k * (volume k * (projectBound e d (2^L) : ℝ)) ≤ (2:ℝ)^(bits e k L) := by
  have hp := Short.bound_le (by omega : 2 ≤ L+e+2) (show d ≤ L+e+2 by omega) (row_bound e L)
  have h : projectBound e d (2^L) ≤ 2^L * (2^((L+e+2)^5) * 2^L) :=
    Nat.mul_le_mul (hd.trans (Nat.lt_two_pow_self (n:=L)).le) (Nat.mul_le_mul_right _ hp)
  have hv : (projectBound e d (2^L) : ℝ) ≤ 2^L * (2^((L+e+2)^5) * 2^L) := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (volume_pos k).le)
    (volume_pos k).le).trans_eq ?_
  simp only [volume,bits,pow_add,two_mul k]
  ring

end MSize
#print axioms MSize.lift_bound
end Cyclic.Orders.Agreement
end
