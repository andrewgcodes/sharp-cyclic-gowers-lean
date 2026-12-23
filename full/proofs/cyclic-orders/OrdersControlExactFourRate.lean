import OrdersControlExactFourBlock

/-! Both shapes fit in a quadratic dimension budget. Horizontal and
pair counts are charged separately, so the purely quadratic case may
use quadratically many horizontal characters. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
open Gate.Compiler (Z)
open Row
open scoped Matrix
variable {r : ℕ} {Y : Type}

variable {A n c : ℕ}

def budget (A n : ℕ) : ℝ := 2^((4+2*A)*n)

lemma fits (_hA : 1 ≤ A) (hn : 2 ≤ n) :
    (16:ℝ) * ((A:ℝ)*n)^2 ≤ budget A n := by
  have hh : (A:ℝ)*n ≤ 2^(A*n) := by exact_mod_cast (Nat.lt_two_pow_self (n := A*n)).le
  have he : 4 + (A*n)*2 ≤ (4+2*A)*n := by nlinarith
  calc
    _ ≤ (2:ℝ)^4 * (2^(A*n))^2 := mul_le_mul (by norm_num)
      (pow_le_pow_left₀ (by positivity) hh 2) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) he

lemma budget_min (hn : 2 ≤ n) : 16 ≤ budget A n := by
  have he : 4 ≤ (4+2*A)*n := by nlinarith
  exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_right₀ (by norm_num) he)

lemma budget_base : (2:ℝ)^(A*n) ≤ budget A n :=
  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n (by omega))

lemma letter_bound (hA : 1 ≤ A) (hn : 2 ≤ n) (hr : r ≤ (A*n)^2) :
    (r:ℝ) ≤ budget A n :=
  (show (r:ℝ) ≤ ((A:ℝ)*n)^2 by exact_mod_cast hr).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 16)).trans (fits hA hn))

def out (A c : ℕ) := 256*A^2 + (1+(4+2*A)*c)

lemma out_pos : 1 ≤ out A c := by unfold out;omega

lemma output_bits (hn : 2 ≤ n) :
    2*(budget A n)^c ≤ (2:ℝ)^(out A c*n) := by
  unfold budget
  rw [← pow_mul,← pow_succ']
  apply pow_le_pow_right₀ (by norm_num)
  calc
    _ ≤ (4+2*A)*n*c+n := Nat.add_le_add_left (by omega) _
    _ = (1+(4+2*A)*c)*n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

variable [Fintype Y]

lemma shape_bound (hA : 1 ≤ A) (hn : 2 ≤ n) (S : Shape r Y) (hr : r ≤ (A*n)^2)
    (hy : Fintype.card Y ≤ (A*n)^2) :
    (Fintype.card (Row r Y) : ℝ) ≤ budget A n ∧ (S.pat.dim 1 : ℝ) ≤ budget A n ∧
      16*(Fintype.card (Row r Y)+S.pat.dim 1) ≤ out A c*n^2 := by
  have hq : 1 ≤ (A*n)^2 := Nat.one_le_pow _ _ (by positivity)
  have hd : Fintype.card (Row r Y)+S.pat.dim 1 ≤ 16*(A*n)^2 := by
    rw [Shape.card]
    have := S.dim
    omega
  have hf : (↑(Fintype.card (Row r Y)+S.pat.dim 1) : ℝ) ≤ budget A n := by
    exact (Nat.cast_le (α := ℝ) |>.mpr hd).trans (by push_cast;exact fits hA hn)
  rw [Nat.cast_add] at hf
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (S.pat.dim 1)],
    by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Row r Y))],?_⟩
  calc
    _ ≤ 16*(16*(A*n)^2) := Nat.mul_le_mul_left _ hd
    _ = 256*A^2*n^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem realize :
    ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ {p r n : ℕ} [NeZero p]
      {Y : Type} [Fintype Y] [DecidableEq Y] (S : Shape r Y), 2 ≤ n →
      r ≤ (A*n)^2 → Fintype.card Y ≤ (A*n)^2 →
      ∀ {u : ZMod p → Vec r} {w : ZMod p → ℂ}, Stable ((2:ℝ)^(A*n)) u w →
      ∀ F, (∃ f : Op r Y, ∃ h : Action S f, h.Error (budget A n) F) →
        ∀ (a : ZMod p) (φ : ZMod p →+ ZMod p), Block (C*n^2) (C*n)
          (fun x => signal u w F (a+φ x)) := by
  intro A hA
  obtain ⟨c,_,h⟩ := block
  refine ⟨out A c,out_pos,?_⟩
  intro p r n _ Y _ _ S hn hr hy u w hs F hh a φ
  obtain ⟨f,hf,hF⟩ := hh
  obtain ⟨hi,hd,hD⟩ := shape_bound (c := c) hA hn S hr hy
  exact h hf (budget_min hn) hi hd hD (output_bits hn) (hs.mono budget_base) F hF a φ

#print axioms realize
end Primitive
end Cyclic.Orders.NearFour.Exact
end
