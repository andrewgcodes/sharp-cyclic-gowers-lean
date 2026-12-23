import OrdersMomentsNearFourScales
import OrdersMomentsNearFourDistance

/-! Any one short arc has bounded total weight, even if it contains the
entire candidate array. An overlapping arc cover therefore suffices. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {I S Y : Type} [Fintype I] [Fintype S] [Fintype Y]
variable {m : ℕ} {η P R : ℝ} {W c : I → ℝ} {D : I → I → ℝ}

lemma weight_le_gate (hW : ∀ i, 0 ≤ W i) (hw : ∀ i, W i ≤ 1) (i : I) :
    weight m η W c D i ≤ gate m η (c i) := by
  rw [weight,div_le_iff₀ (H_pos m η hW D i),mul_comm (W i)]
  exact mul_le_mul_of_nonneg_left ((hw i).trans (H_one _ _ hW D i)) (gate_pos _ _ _).le

lemma H_cluster (hη : 0 < η) (hW : ∀ i, 0 ≤ W i) (u : Finset I) (i : I)
    (hd : ∀ j ∈ u, D i j ≤ 1/B m η) :
    1 + Real.exp (-1) * (∑ j ∈ u, W j) ≤ H m η W D i := by
  rw [H,mul_sum]
  apply add_le_add le_rfl
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ u)
    (fun j _ _ => mul_nonneg (hW j) (kernel_pos _ _ _).le))
  intro j hj
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (kernel_near m hη (hd j hj)) (hW j)

lemma cluster_weight (hη : 0 < η) (hW : ∀ i, 0 ≤ W i) (c : I → ℝ) (u : Finset I)
    (hd : ∀ i ∈ u, ∀ j ∈ u, D i j ≤ 1/B m η) :
    ∑ i ∈ u, weight m η W c D i ≤ Real.exp 1 := by
  let s := ∑ i ∈ u, W i
  let v := 1 + Real.exp (-1) * s
  have hs : 0 ≤ s := sum_nonneg fun i _ => hW i
  have hv : 0 < v := by unfold v; positivity
  have hw (i) (hi : i ∈ u) : weight m η W c D i ≤ W i / v := by
    have hh : v ≤ H m η W D i := H_cluster hη hW u i (hd i hi)
    refine le_trans ?_ (div_le_div_of_nonneg_left (hW i) hv hh)
    apply div_le_div_of_nonneg_right _ (H_pos m η hW D i).le
    exact mul_le_of_le_one_right (hW i) (gate_le_one m hη _)
  refine (sum_le_sum hw).trans ?_
  rw [← sum_div,div_le_iff₀ hv]
  change s ≤ Real.exp 1 * (1 + Real.exp (-1) * s)
  rw [mul_add,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,mul_one]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma cluster_cover (hm : Fintype.card I ≤ 2^m) (hη : 0 < η)
    (hW : ∀ i, 0 ≤ W i) (hw : ∀ i, W i ≤ 1)
    (U : Finset (Finset I)) (hu : (U.card : ℝ) ≤ P)
    (hcover : ∀ i, η/4 ≤ c i → ∃ u ∈ U, i ∈ u)
    (hd : ∀ u ∈ U, ∀ i ∈ u, ∀ j ∈ u, D i j ≤ 1/B m η) :
    1 + ∑ i, weight m η W c D i ≤ 2 + Real.exp 1 * P := by
  let w := weight m η W c D
  have hn (i) : 0 ≤ w i := weight_nonneg _ _ hW _ _ _
  let charge := fun i (u : Finset I) => if i ∈ u then w i else 0
  have hp (i u) : 0 ≤ charge i u := by unfold charge;split; exact hn _;exact le_rfl
  have hcharge (i) : w i ≤ Real.exp (-(m:ℝ)) + ∑ u ∈ U, charge i u := by
    by_cases hh : η/4 ≤ c i
    · obtain ⟨u,hu,hi⟩ := hcover i hh
      have he := single_le_sum (s := U) (f := charge i) (fun v _ => hp i v) hu
      rw [show charge i u = w i from if_pos hi] at he
      exact he.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · exact ((weight_le_gate hW hw i).trans (gate_low m hη (le_of_not_ge hh))).trans
        (le_add_of_nonneg_right (sum_nonneg fun u _ => hp i u))
  have hs : (∑ i, ∑ u ∈ U, charge i u) ≤ Real.exp 1 * P := by
    rw [sum_comm]
    have hsum (u) (hu : u ∈ U) : ∑ i, charge i u ≤ Real.exp 1 := by
      simp only [charge,sum_ite_mem,univ_inter]
      exact cluster_weight hη hW c u (hd u hu)
    refine (sum_le_sum hsum).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  have ht := sum_le_sum (s := univ) (fun i _ => hcharge i)
  rw [sum_add_distrib] at ht
  have hsmall := charge_tail hm univ (fun _ => Real.exp (-(m:ℝ))) (fun _ _ => le_rfl)
  change 1 + ∑ i, w i ≤ _
  linarith only [ht,hsmall,hs]

theorem normalizer [Nonempty S] {g : Y → ℝ} {φ : I → Y → ℂ} {z : S → Y}
    (hm : Fintype.card I ≤ 2^m) (hη : 0 < η) (hR : 0 < R) (y : I → ℝ)
    (hp : Packed η (B m η) P g φ) (hz : Adequate η g φ z) :
    1 + ∑ i, weights m η R y (g ∘ z) (fun j => φ j ∘ z) i ≤ 2 + Real.exp 1 * P := by
  obtain ⟨U,hu,hcover,hdiam⟩ := hp
  unfold weights
  refine cluster_cover hm hη (fun _ => taper_nonneg _ _ _) (fun _ => taper_le_one _ hR _)
    U hu ?_ ?_
  · intro i hi
    exact hcover i (by linarith [(abs_le.mp (hz.1 i)).2])
  · intro u hU i hi j hj
    exact distance_le (fun s => hdiam u hU i hi j hj (z s))

#print axioms cluster_weight
#print axioms normalizer
end Cyclic.Orders.NearFour.Selector
end
