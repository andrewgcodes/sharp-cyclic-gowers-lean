import SharpControlPlateau

/-!
# Linearizing a full interval

No endpoint condition or normalization on the original integer curve
is required. The suspension has the same commutator height, and the
decoder budget is uniform in the curve, modulus and original model.
-/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Control.Period Finset
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
variable {B L : ℝ} {d D M p : ℕ} {G : Model d}

def segmentBudget (D M : ℕ) (L B : ℝ) := (1+B+L)*(1+(D:ℝ)+M)^1248

lemma segmentBudget_nonneg (D M : ℕ) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    0 ≤ segmentBudget D M L B := by unfold segmentBudget;positivity

variable [NeZero p]

/-- Uniform approximation in mean by a genuine p-periodic linear orbit. -/
theorem segment_lift (hd : d ≤ D) (hM : 1 ≤ M) (hG : G.PresentationHeight M)
    (hL : 0 ≤ L) (hB : 0 < B) (hp : B ≤ p) {g : ℤ → Vec d} (hg : G.Curve g)
    {F : Vec d → ℂ} (hF : G.Decoder 1 L F) :
    ∃ (v : Vec (Control.Period.dim G)) (A : Vec (Control.Period.dim G) → ℂ),
      (H G).Linear p v ∧ (H G).Decoder 1 (segmentBudget D M L B) A ∧
        (𝔼 x : ZMod p, ‖F (g x.val) - A ((H G).orbit v x)‖) ≤ 4/B := by
  obtain ⟨v,A,hv,hA,he⟩ := suspend hg hM hG hF hL (plateau_cut hB.le) (0 : ZMod p) 0
  have hcost : (1+B+L)*(1+(d:ℝ)+M)^1248 ≤ segmentBudget D M L B := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_left (add_le_add_right (Nat.cast_le.mpr hd) _) _) _
  refine ⟨v,A,hv,decoder_weaken hA hcost,le_trans ?_ (plateau_mean hB hp)⟩
  apply expect_le_expect
  intro x _
  rw [he,sub_zero,Nat.cast_zero,add_zero,← one_sub_mul,norm_mul,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF.1 _)

/-- Changing a bounded test by a small mean error changes every unit-signal
correlation by at most that error. -/
lemma segment_error {f a b : ZMod p → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖𝔼 x, f x * conj (a x)‖ ≤
      ‖𝔼 x, f x * conj (b x)‖ + 𝔼 x, ‖a x - b x‖ := by
  apply sub_le_iff_le_add'.mp
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
  intro i _
  rw [← mul_sub,← map_sub,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf _)

theorem segment_bound (hd : 1 + Balance.cost G < D) (hM : 1 ≤ M)
    (hG : G.PresentationHeight M) (hL : 0 ≤ L) (hB : 0 < B) (hp : B ≤ p)
    {g : ℤ → Vec d} (hg : G.Curve g) {F : Vec d → ℂ} (hF : G.Decoder 1 L F)
    {f : ZMod p → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ}
    (hc : ∀ e, e < D → ∀ J : Model e, J.PresentationHeight M →
      ∀ v, J.Linear p v → ∀ A, J.Decoder 1 (segmentBudget D M L B) A →
        ‖𝔼 x, f x * conj (A (J.orbit v x))‖ ≤ η) :
    ‖𝔼 x, f x * conj (F (g x.val))‖ ≤ η + 4/B := by
  have hdim : Control.Period.dim G < D := by rw [Control.Period.dim_eq];exact hd
  have hle : d ≤ Balance.cost G := by
    simpa [Balance.cost] using (sum_le_sum (s := univ) (f := fun _ => 1) (g := G.w) (fun i _ => G.positive i))
  obtain ⟨v,A,hv,hA,herr⟩ := segment_lift (show d ≤ D by omega) hM hG hL hB hp hg hF
  exact (segment_error (a := fun x => F (g x.val)) (b := fun x => A ((H G).orbit v x)) hf).trans
    (add_le_add (hc _ hdim _ (presentation hM hG) v hv A hA) herr)

#print axioms segment_lift
#print axioms segment_bound
end Cyclic.Sharp.Obstruction
