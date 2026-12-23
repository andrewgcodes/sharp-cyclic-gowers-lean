import OrdersLowerNearFourLift

/-! Only the number of variables and the cube dimension enter the
density loss in tiling. The auxiliary prime can be chosen after all
parameters, including the full size of the original modulus. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Tile
open Finset Counting Cube
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {N M J b k n : ℕ}

def loss (k b : ℕ) := (k+2)*(b*(k+1))

lemma choose_prime (k N P : ℕ) [NeZero N] :
    ∃ M J : ℕ, Nat.Prime M ∧ P ≤ M ∧ 0 < J ∧ N*((k+1)*J) ≤ M ∧ M ≤ 2^(k+2)*(J*N) := by
  let D := N*(k+1)
  have hD : 0 < D := Nat.mul_pos (NeZero.pos N) (Nat.succ_pos _)
  obtain ⟨M,hM,hp⟩ := Nat.exists_infinite_primes (max P D)
  have hl := le_of_max_le_right hM
  let J := M/D
  have hJ : 1 ≤ J := (Nat.le_div_iff_mul_le hD).mpr (by simpa using hl)
  refine ⟨M,J,hp,le_of_max_le_left hM,hJ,?_,?_⟩
  · rw [← mul_assoc]; exact Nat.mul_div_le M D
  have he : M < (J+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  calc
    _ ≤ (2*J)*D := he.le.trans (Nat.mul_le_mul_right _ (by omega))
    _ = (k+1)*2*(J*N) := by unfold D;ring
    _ ≤ _ := by
      rw [pow_succ _ (k+1)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

lemma card_compare [NeZero N] [NeZero M] (h : M ≤ 2^(k+2)*(J*N)) (b : ℕ) :
    size (Params k (Power b M)) ≤
      (2:ℝ)^loss k b * size (Params k (Index b J)) * size (Params k (Power b N)) := by
  have he : M^(b*(k+1)) ≤ 2^loss k b * J^(b*(k+1)) * N^(b*(k+1)) := by
    refine (Nat.pow_le_pow_left h _).trans_eq ?_
    rw [mul_pow,mul_pow,← pow_mul,loss,mul_assoc]
  simp only [size,Params,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_succ]
  simp only [pow_mul] at he
  exact_mod_cast he

theorem lift_density [NeZero N] [NeZero M] (h : N*((k+1)*J) ≤ M)
    (hu : M ≤ 2^(k+2)*(J*N)) {A : Power b N → Prop} {q : Power b N → ℝ}
    (hq : eps n ≤ pr (exactCube (d := k) A q)) :
    eps (n+loss k b) ≤ pr (exactCube (d := k) (liftSet M ((k+1)*J) A) (q ∘ read N)) := by
  rw [le_pr] at hq ⊢
  have hcount : size (Params k (Index b J)) * num (exactCube (d := k) A q) ≤
      num (exactCube (d := k) (liftSet M ((k+1)*J) A) (q ∘ read N)) := by
    unfold size num
    exact_mod_cast lift_count h A q
  have hp : 0 < (2:ℝ)^loss k b := by positivity
  apply le_trans _ hcount
  refine (mul_le_mul_of_nonneg_left (card_compare hu b) (eps_pos _).le).trans ?_
  rw [eps,pow_add,← div_div,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hp.ne',
    mul_comm _ (size (Params k (Index b J))),mul_assoc]
  exact mul_le_mul_of_nonneg_left hq (size_nonneg _)

#print axioms choose_prime
#print axioms lift_density
end Cyclic.Orders.NearFour.Tile
end
