import OrdersRadixMeasurePair
import OrdersCrossingCommon

/-! Choose a single seed for an arbitrary finite law.
Only the occupied points need a success bound and their
projections can be dependent. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} [Fintype I] [Fintype X] {T : ℕ} {ε δ : ℝ}


theorem freeze_law {Y : Type} [Fintype Y] [Nonempty Y] (μ : Law X)
    (good : X → Y → Prop) (hg : ∀ x, 0 < μ.mass x →
      1-δ ≤ 𝔼 y, if good x y then (1:ℝ) else 0) :
    ∃ y, 1-δ ≤ μ.probability (fun x => good x y) := by
  have he : (𝔼 y, μ.probability (fun x => good x y)) =
      μ.avg (fun x => 𝔼 y, if good x y then (1:ℝ) else 0) := by
    simp only [Law.probability,Law.avg,expect_sum_comm,← mul_expect]
  obtain ⟨y,_,hy⟩ := exists_le_of_le_expect univ_nonempty
    ((μ.le_avg (f:=fun x => 𝔼 y, if good x y then (1:ℝ) else 0) hg).trans_eq he.symm)
  exact ⟨y,hy⟩

theorem accurate_mass [Fact (Nat.Prime P)] [NeZero T] (ht : T ≤ P) (hε : 0 < ε)
    (hs : 32*(Fintype.card I:ℝ) ≤ T*(δ*ε^2))
    {F : I → ZMod P → ℂ} (hf : ∀ i, Bdd (F i)) :
    1-δ ≤ 𝔼 z, if accurate F T ε z then (1:ℝ) else 0 := by
  let D := fun z i => ‖probe T z (F i) - 𝔼 x, F i x‖^2
  have hm : (𝔼 z, ∑ i, D z i) ≤ δ*ε^2 := by
    rw [expect_sum_comm]
    refine (sum_le_sum (s:=univ) (fun i _ => probe_mse ht (hf i))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,
      div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos T))]
    rwa [mul_comm (Fintype.card I:ℝ),mul_comm (δ*ε^2)]
  have hh (z : Seed P) :
      ε^2 ≤ (if accurate F T ε z then (1:ℝ) else 0)*ε^2 + ∑ i, D z i := by
    split
    · rw [one_mul]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    next hn =>
      rw [zero_mul,zero_add]
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact (pow_le_pow_left₀ hε.le (le_of_not_ge hi) 2).trans
        (single_le_sum (f:=D z) (fun _ _ => sq_nonneg _) (mem_univ i))
  have ha := expect_le_expect (s:=univ) (fun z _ => hh z)
  rw [Fintype.expect_const,expect_add_distrib,← expect_mul] at ha
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hε)
  linarith only [ha,hm]

#print axioms freeze_law
#print axioms accurate_mass

end Cyclic.Orders.Joint.Radix
end
