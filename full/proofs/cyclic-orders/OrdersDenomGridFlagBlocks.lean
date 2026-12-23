import OrdersLayersExactFourDefs
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! The simultaneous skew estimates can be summed over different
decompositions of each of the step slots, with no loss for fixed
values written as single blocks. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset NearFour
open scoped Classical BigOperators
set_option autoImplicit false

theorem blocks_error {r m M : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hM : 1 ≤ M)
    (small : Fin r → Vec m → Prop) (B : (Fin r → Vec m) → ℝ)
    (hB : ∀ (z : Fin r → Vec m) (i : Fin r),
      ∃ L : Vec m →ₗ[ℝ] ℝ, ∀ u, B (Function.update z i u) = L u)
    (h : ∀ z, (∀ i, small i (z i)) → ∃ n : ℤ, |B z - n| ≤ δ)
    (z : Fin r → Vec m) (hz : ∀ i, Exact.Cubic.Blocks (small i) M (z i)) :
    ∃ n : ℤ, |B z - n| ≤ (M:ℝ)^r * δ := by
  let F : MultilinearMap ℝ (fun _ : Fin r => Vec m) ℝ :=
    MultilinearMap.mk' B (by
      intro w i x y
      obtain ⟨L,hL⟩ := hB w i
      rw [hL,hL,hL,map_add]) (by
      intro w i c x
      obtain ⟨L,hL⟩ := hB w i
      rw [hL,hL,map_smul])
  unfold Exact.Cubic.Blocks at hz
  choose n hn u hu he using hz
  have eq : B z = ∑ j : ∀ i, Fin (n i), B (fun i => u i (j i)) := by
    change F z = ∑ j : ∀ i, Fin (n i), F (fun i => u i (j i))
    rw [← F.map_sum u,show (fun i => ∑ k, u i k) = z from funext he]
  have hv (j : ∀ i, Fin (n i)) : ∃ k : ℤ, |B (fun i => u i (j i)) - k| ≤ δ :=
    h _ (fun i => hu i (j i))
  choose k hk using hv
  have hcard : Fintype.card (∀ i, Fin (n i)) ≤ M^r := by
    rw [Fintype.card_pi]
    simpa only [Fintype.card_fin,prod_const,card_univ] using
      (prod_le_prod (s := (univ : Finset (Fin r))) (f := fun i => Fintype.card (Fin (n i)))
        (g := fun _ => M) (fun _ _ => Nat.zero_le _)
        (fun i _ => (Fintype.card_fin _).le.trans (hn i)))
  refine ⟨∑ j, k j,?_⟩
  rw [eq,Int.cast_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hk j).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul (by exact_mod_cast hcard) le_rfl hδ
    (pow_nonneg (zero_le_one.trans (Nat.one_le_cast.mpr hM)) _)

#print axioms blocks_error
end Cyclic.Orders.Flag
end
