import OrdersLowerCompanionDefs
import OrdersGowersRestriction
import OrdersRectCompanionDefs

/-! The cube-density inequality with all ambient cubes counted,
including repetitions. A factor of two in the ambient size covers
both the product and prime embeddings. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

def largeK (k n : ℕ) : ℕ := 2^((2*n+1)*2^k)

lemma largeK_pos (k n : ℕ) : 0 < largeK k n := by unfold largeK; positivity

variable {k n S K : ℕ} {H : Type} [AddCommGroup H] [Fintype H]

theorem internal_density (A : H → Prop) (k : ℕ) :
    pr A ^ (2^k) ≤ pr (inside (d := k) A) := by
  have h := base_to_all (k := k) (fun _ => True) A (fun _ => (0:ℤ)) (fun _ _ => trivial)
  have he : pr (fun c : Params k H => exactCube (fun _ => True) (fun _ => (0:ℤ)) c ∧ A c.2) =
      pr A := by
    simp only [exactCube,inside,alt,smul_zero,sum_const_zero,implies_true,eq_self,
      true_and]
    rw [pr_pair (fun _ : Fin k → H => A),Law.avg_const]
  rw [he] at h
  exact h.trans (pr_mono fun _ hx => hx.1)

lemma cube_count (A : H → Prop) (hK : 0 < K)
    (h : 1 / (K:ℝ) ≤ pr (inside (d := k) A)) : CubeCount k K A := by
  rw [le_pr,one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ) < K)] at h
  unfold Counting.size Counting.num at h
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_succ] at h
  unfold CubeCount
  exact_mod_cast h

theorem GridEmbedding.cube_count (g : GridEmbedding n S H) (k : ℕ)
    (hH : Fintype.card H ≤ 2*(4*S)^n) : CubeCount k (largeK k n) g.A := by
  have he : 1 / (2:ℝ)^(2*n+1) ≤ pr g.A := by
    rw [g.pr_A,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h : (Fintype.card H:ℝ) ≤ 2 * (4*(S:ℝ))^n := by exact_mod_cast hH
    refine h.trans_eq ?_
    rw [mul_pow,pow_succ,pow_mul]
    norm_num
    ring
  apply Companion.cube_count g.A (largeK_pos k n)
  refine le_trans ?_ (internal_density g.A k)
  have hh := pow_le_pow_left₀ (by positivity) he (2^k)
  simpa only [largeK,Nat.cast_pow,Nat.cast_ofNat,pow_mul,div_pow,one_pow] using hh

#print axioms internal_density
#print axioms GridEmbedding.cube_count
end Cyclic.Orders.Companion
end
