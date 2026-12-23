import OrdersFractionRead

/-! A common alphabet from bounded alphabets on
both lines. Keep labels occurring in sufficiently many
columns. No entropy estimate is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Y I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq I] {n m : ℕ}


def common (B : Y → Finset I) (k : ℕ) :=
  (univ.biUnion B).filter fun i => eps k ≤ pr (fun y => i ∈ B y)

lemma common_card (B : Y → Finset I) (hb : ∀ y, (B y).card ≤ 2^m) (k : ℕ) :
    (common B k).card ≤ 2^(m+k) := by
  let S := common B k
  have hu : (S.card:ℝ)*eps k ≤ 2^m := by
    calc
      _ = ∑ _i ∈ S, eps k := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, pr (fun y => i ∈ B y) :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ 2^m := by
        simp_rw [Gowers.pr_expect]
        rw [← expect_sum_comm]
        refine expect_le univ_nonempty (fun y _ => ?_)
        rw [@sum_boole I ℝ _ (fun j => j ∈ B y) (fun _ => Classical.propDecidable _) S]
        let T := @Finset.filter I (fun i => i ∈ B y) (fun _ => Classical.propDecidable _) S
        have he : T.card ≤ 2^m := (card_le_card (show T ⊆ B y from
          fun _ hi => (@Finset.mem_filter I (fun i => i ∈ B y) (fun _ => Classical.propDecidable _) _ _).mp hi |>.2)).trans (hb y)
        exact_mod_cast he
  rw [eps,mul_one_div,div_le_iff₀ (by positivity),← pow_add] at hu
  exact_mod_cast hu

lemma low_frequency (B : Y → Finset I) (k : ℕ) {i : I} (hi : i ∉ common B k) :
    pr (fun y => i ∈ B y) ≤ eps k := by
  by_contra! hh
  obtain ⟨y,hy⟩ := Cube.pr_exists ((eps_pos _).trans hh)
  exact hi (mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,mem_univ _,hy⟩,hh.le⟩)

#print axioms common_card
#print axioms low_frequency

end Cyclic.Orders.Joint.Fraction
end
