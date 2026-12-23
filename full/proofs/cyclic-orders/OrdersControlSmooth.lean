import OrdersControlFlow
import OrdersCoordDecoder
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform estimates on a compact parameter set

A single smooth displacement map controls every small left step.
The unbounded orbit coefficients have disappeared from its parameters.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open scoped ContDiff
set_option autoImplicit false
variable {d n : ℕ}

lemma small_bound {A B E : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : A × B → E}
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ a, f (a,0) = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : A, ‖a‖ ≤ 1 → ∀ b : B, ‖b‖ ≤ 1 → ‖f (a,b)‖ ≤ C * ‖b‖ := by
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : A × B) 1) (isCompact_closedBall _ _)
  refine ⟨max 1 K,le_max_left _ _,fun a ha b hb => ?_⟩
  have h := hK.dist_le_mul (a,b) (by simpa [Metric.mem_closedBall,Prod.norm_def] using And.intro ha hb)
    (a,0) (by simp [Metric.mem_closedBall,Prod.norm_def,ha])
  simp only [h0,dist_zero_right,Prod.dist_eq,dist_self,max_eq_right (norm_nonneg _)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

lemma smooth_bin (j : ℕ) : ContDiff ℝ ∞ (bin j) := by
  induction j with
  | zero => exact contDiff_const
  | succ j ih =>
    exact (ih.mul (contDiff_id.sub (contDiff_const (c := (j:ℝ))))).div_const _

lemma smooth_curve : ContDiff ℝ ∞ (fun x : Vec n × ℝ => curve x.1 x.2) := by
  unfold curve
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul ((smooth_bin _).comp contDiff_snd)

variable (G : Model d)

lemma smooth_eval : ContDiff ℝ ∞ (fun x : Coeff G × ℝ => eval G x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  have h : ContDiff ℝ ∞ (fun x : Coeff G × ℝ => x.1 i) :=
    contDiff_pi.mp contDiff_fst i
  exact smooth_curve.comp (h.prodMk contDiff_snd)

lemma smooth_tick : ContDiff ℝ ∞ (tick G) :=
  (contDiff_apply ℝ ℝ _).comp (raw G).encode_smooth

lemma smooth_time : ContDiff ℝ ∞ (fun z : Jet G × ℝ => atTime G z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  have h : ContDiff ℝ ∞ (fun z : Jet G × ℝ => terms G ((raw G).encode z.1) i) := by
    apply contDiff_pi.mpr
    intro j
    exact ((contDiff_apply ℝ ℝ _).comp (raw G).encode_smooth).comp contDiff_fst
  exact smooth_curve.comp (h.prodMk contDiff_snd)

def shift (a : Coeff G) (s : ℝ) (b : Jet G) :=
  G.mul (G.mul (eval G a (s+tick G b)) (atTime G b s)) (G.inv (eval G a s))

lemma smooth_shift : ContDiff ℝ ∞ (fun z : (Coeff G × ℝ) × Jet G => shift G z.1.1 z.1.2 z.2) := by
  have hs : ContDiff ℝ ∞ (fun z : (Coeff G × ℝ) × Jet G => z.1.2) := contDiff_fst.snd
  have hb : ContDiff ℝ ∞ (fun z : (Coeff G × ℝ) × Jet G => z.2) := contDiff_snd
  have ha : ContDiff ℝ ∞ (fun z : (Coeff G × ℝ) × Jet G => z.1.1) := contDiff_fst.fst
  have he := (smooth_eval G).comp (ha.prodMk (hs.add ((smooth_tick G).comp hb)))
  have ht := (smooth_time G).comp (hb.prodMk hs)
  have hv := G.smooth_inv.comp ((smooth_eval G).comp (ha.prodMk hs))
  exact G.smooth_mul.comp ((G.smooth_mul.comp (he.prodMk ht)).prodMk hv)

lemma coeff_norm {a : Coeff G} (ha : a ∈ Set.Icc 0 1) : ‖a‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ a i j from ha.1 i j)]
  exact ha.2 i j

theorem shift_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : Coeff G, a ∈ Set.Icc 0 1 → ∀ s : ℝ, s ∈ Set.Icc 0 1 →
      ∀ b : Jet G, ‖b‖ ≤ 1 → ‖tick G b‖ ≤ C*‖b‖ ∧ ‖shift G a s b‖ ≤ C*‖b‖ := by
  have h := ((smooth_tick G).comp contDiff_snd).prodMk (smooth_shift G)
  obtain ⟨C,hC,hb⟩ := small_bound h (by intro x;simp [shift])
  refine ⟨C,hC,fun a ha s hs b h₁ => ?_⟩
  have h₂ : ‖(a,s)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le (coeff_norm G ha) ((Real.norm_of_nonneg hs.1).le.trans hs.2)
  exact max_le_iff.mp (hb _ h₂ b h₁)

#print axioms small_bound
#print axioms shift_bound
end Cyclic.Orders.Nil.Period
