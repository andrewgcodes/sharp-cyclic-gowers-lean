import OrdersRectCompanionRadix
import Mathlib.NumberTheory.Bertrand

/-! Theorem 1.4, the two ambient groups for a common grid.
In the prime case the strict upper bound follows from compositeness
of twice the radix power. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

theorem product_grid (n S : ℕ) (_hS : 0 < S) :
    Nonempty (GridEmbedding n S (Fin n → ZMod (4*S))) :=
  ⟨productEmbedding n S⟩

theorem prime_grid (n S : ℕ) (hn : 0 < n) (hS : 0 < S) :
    ∃ p : ℕ, Nat.Prime p ∧ (4*S)^n < p ∧ p < 2*(4*S)^n ∧
      Nonempty (GridEmbedding n S (ZMod p)) := by
  have h : 1 < (4*S)^n := (by omega : 1 < 4*S).trans_le (Nat.le_self_pow hn.ne' _)
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul _ (by omega : (4*S)^n ≠ 0)
  refine ⟨p,hp,hlo,lt_of_le_of_ne hhi ?_,⟨primeEmbedding n S hlo.le⟩⟩
  intro heq
  rcases hp.eq_one_or_self_of_dvd 2 ⟨_,heq⟩ with he|he <;> omega

namespace GridEmbedding
variable {n S p : ℕ}

lemma product_card [NeZero (4*S)] (g : GridEmbedding n S (Fin n → ZMod (4*S))) :
    Fintype.card (Fin n → ZMod (4*S)) = 4^n * (univ.filter g.A).card := by
  rw [g.card,Fintype.card_fun,Fintype.card_fin,ZMod.card,mul_pow]

lemma prime_card [NeZero p] (g : GridEmbedding n S (ZMod p))
    (hlo : (4*S)^n < p) (hhi : p < 2*(4*S)^n) :
    4^n * (univ.filter g.A).card < Fintype.card (ZMod p) ∧
    Fintype.card (ZMod p) < 2 * 4^n * (univ.filter g.A).card := by
  rw [g.card,ZMod.card,mul_assoc,←mul_pow]
  exact ⟨hlo,hhi⟩

lemma density {H : Type} [AddCommGroup H] [Fintype H] (g : GridEmbedding n S H)
    (hi : Fintype.card H ≤ 2*(4*S)^n) : eps (2*n+1) ≤ Cube.pr g.A := by
  rw [eps,g.pr_A,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he : (Fintype.card H : ℝ) ≤ 2*(4*(S:ℝ))^n := by exact_mod_cast hi
  exact he.trans_eq (by rw [mul_pow,pow_succ, pow_mul]; ring)

lemma product_density [NeZero (4*S)] (g : GridEmbedding n S (Fin n → ZMod (4*S))) :
    Cube.pr g.A = eps (2*n) := by
  have hp : 0 < 4*S := Nat.pos_of_ne_zero (NeZero.ne _)
  have hs : 0 < S := by omega
  rw [g.pr_A,Fintype.card_fun,Fintype.card_fin,ZMod.card,eps,pow_mul]
  push_cast
  rw [mul_pow]
  field_simp
  norm_num

lemma prime_density [NeZero p] (g : GridEmbedding n S (ZMod p)) (hhi : p < 2*(4*S)^n) :
    eps (2*n+1) < Cube.pr g.A := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [eps,g.pr_A,ZMod.card,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  have he : (p : ℝ) < 2*(4*(S:ℝ))^n := by exact_mod_cast hhi
  exact he.trans_eq (by rw [mul_pow,pow_succ,pow_mul]; ring)

#print axioms product_card
#print axioms prime_card
#print axioms product_density
#print axioms prime_density
end GridEmbedding
#print axioms product_grid
#print axioms prime_grid
end Cyclic.Orders.Companion
end
