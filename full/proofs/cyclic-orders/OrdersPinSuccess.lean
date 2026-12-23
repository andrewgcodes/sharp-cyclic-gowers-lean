import OrdersPinTransfer

/-! A common test on a row yields a lower bound on weighted
success after any further restriction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {I X Y G : Type} [Fintype I] [Fintype X] [Fintype Y] [AddCommGroup G]
  {y : Y → G} {x : X → G} {F : I → Y → ℂ} {H : I → X → ℂ}
  {active : I → Prop} {u : I → ℝ} {p D ε L η α : ℝ}

lemma row_lower (hy : Function.Injective y) (hp : 0 < p)
    (hY : Fintype.card Y ≤ p) (hx : Fintype.card X ≤ p) (hX : η*p ≤ Fintype.card X)
    (hD : (links y x).card ≤ D*p) (hu : ∀ i, 0 ≤ u i)
    (ha : ∀ i, 0 < u i → active i) (h : Agrees y x F H active ε)
    (hH : ∀ i, active i → ∀ a, ‖H i a‖ = 1) (hF : ∀ i, active i → ∀ b, ‖F i b‖ = 1)
    (V : Y → ℂ) (hV : Gowers.Bdd V) (hl : 0 ≤ L) (hε : 0 ≤ ε)
    (hgood : ∀ i, active i → p*L ≤ ‖∑ b, V b * F i b‖)
    (hgain : 2 * D * α + ε ≤ η*L^2) :
    p * ((∑ i, u i)^2 * (2 * D * α)) ≤ D * rowEnergy u H := by
  obtain ⟨w,hw,hc⟩ := common_lower hu V hV F (mul_nonneg hp.le hl)
    (fun i hi => hgood i (ha i hi))
  let A := ∑ b, ‖mix u (fun i => w i * F i b)‖^2
  let s := ∑ i, u i
  have hlo : s^2*L^2*p ≤ A := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = (s*(p*L))^2 := by ring
      _ ≤ _ := hc.trans (mul_le_mul_of_nonneg_right hY
        (sum_nonneg fun _ _ => sq_nonneg _))
  have hhi := (comparison hy hu ha h hH hF w hw).trans
    (mul_le_mul_of_nonneg_right hD (rowEnergy_nonneg hu H))
  apply le_of_mul_le_mul_left _ hp
  let r := (Fintype.card X:ℝ)
  have h₁ : (η*p)*(s^2*L^2*p) ≤ r*A :=
    (mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ s^2*L^2*p)).trans
      (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _))
  have h₂ : r*((Fintype.card Y:ℝ)*(s^2*ε)) ≤ p*(p*(s^2*ε)) :=
    mul_le_mul hx (mul_le_mul_of_nonneg_right hY (by positivity)) (by positivity) hp.le
  calc
    _ = p*p*s^2*(2*D*α) := by ring
    _ ≤ p*p*s^2*(η*L^2-ε) := mul_le_mul_of_nonneg_left
      (le_sub_iff_add_le.mpr hgain) (by positivity)
    _ = (η*p)*(s^2*L^2*p) - p*(p*(s^2*ε)) := by ring
    _ ≤ r*A - r*((Fintype.card Y:ℝ)*(s^2*ε)) := sub_le_sub h₁ h₂
    _ = r*(A-(Fintype.card Y:ℝ)*(s^2*ε)) := (mul_sub ..).symm
    _ ≤ D*p*rowEnergy u H := hhi
    _ = _ := by ring

lemma row_upper (hu : ∀ i, 0 ≤ u i) (hp : 0 < p) (hx : Fintype.card X ≤ p) (hα : 0 ≤ α)
    (hH : ∀ i, 0 < u i → ∀ a, ‖H i a‖ = 1) :
    rowEnergy u H ≤ p*((∑ i, u i)^2 * α + pair u (fun i j => overlap p α (H i) (H j))) := by
  rw [← pair_const,← pair_add,← pair_scale]
  refine pair_mono hu fun i j hi hj => ?_
  unfold overlap
  split
  · calc
      _ ≤ ∑ _ : X, (1:ℝ) := (norm_sum_le _ _).trans
        (sum_le_sum fun a _ => (ratio_norm a (hH i hi a) (hH j hj a)).le)
      _ = (Fintype.card X:ℝ) := by simp
      _ ≤ _ := hx.trans (le_mul_of_one_le_right hp.le (by linarith))
  next he => simpa using (not_le.mp he).le

theorem success_of_test (μ : Law I) (w : I → ℝ) (hy : Function.Injective y)
    (hp : 0 < p) (hD : 0 < D) (hY : Fintype.card Y ≤ p) (hx : Fintype.card X ≤ p)
    (hX : η*p ≤ Fintype.card X) (hd : (links y x).card ≤ D*p)
    (h : Agrees y x F H (fun i => 0 < w i) ε)
    (hH : ∀ i, 0 < w i → ∀ a, ‖H i a‖ = 1) (hF : ∀ i, 0 < w i → ∀ b, ‖F i b‖ = 1)
    (V : Y → ℂ) (hV : Gowers.Bdd V) (hl : 0 ≤ L) (hε : 0 ≤ ε) (hα : 0 ≤ α)
    (hgood : ∀ i, 0 < w i → p*L ≤ ‖∑ b, V b * F i b‖)
    (hgain : 2 * D * α + ε ≤ η*L^2) :
    Success μ w (fun i j => overlap p α (H i) (H j)) α := by
  intro v hv hvw
  let u := fun i => μ.mass i * v i
  have hu (i) : 0 ≤ u i := mul_nonneg (μ.nn i) (hv i)
  have ha (i) (hi : 0 < u i) : 0 < w i :=
    (pos_of_mul_pos_right hi (μ.nn i)).trans_le (hvw i)
  have hlo := row_lower hy hp hY hx hX hd hu ha h hH hF V hV hl hε hgood hgain
  have hhi := row_upper hu hp hx hα (fun i hi => hH i (ha i hi))
  let R := fun i j => overlap p α (H i) (H j)
  have H₀ : α*(∑ i, u i)^2 ≤ pair u R := by
    apply le_of_mul_le_mul_left _ (mul_pos hD hp)
    change p*((∑ i, u i)^2*(2*D*α)) ≤ D*rowEnergy u H at hlo
    change rowEnergy u H ≤ p*((∑ i, u i)^2*α + pair u R) at hhi
    nlinarith only [hlo,mul_le_mul_of_nonneg_left hhi hD.le]
  apply H₀.trans_eq
  simp only [pair,u,Law.avg,mul_sum,R]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms success_of_test
end Cyclic.Orders.Joint.Pin
end
