import OrdersDescentMass
import OrdersDescentCubes
import OrdersPeel

/-! Quantitative passage from a continuous torus estimate to finite sets
of actual characters on any compact connected Hausdorff abelian group. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp Module Filter
open scoped Classical BigOperators
set_option autoImplicit false

def CompactRank (s : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n →
    ∀ {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
      [T2Space X] [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
      (m : Measure X) [IsProbabilityMeasure m] [m.IsAddLeftInvariant] [m.WeaklyRegular]
      (f : X → ℂ), AEStronglyMeasurable f m → (∀ᵐ x ∂m, ‖f x‖ ≤ 1) →
      eps n ≤ ‖avg m s f‖ → ∃ S : Finset (chars X),
        finrank ℤ (Submodule.span ℤ (S : Set (chars X))) ≤ C*n^C ∧
        eps (C*n) ≤ ∑ χ ∈ S, ‖coeff m f χ‖^2

namespace Dual
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  (m : Measure X) [IsProbabilityMeasure m] [m.IsAddLeftInvariant] [m.WeaklyRegular]
  {f : X → ℂ} {n s : ℕ}

theorem approx_mass (hf : AEStronglyMeasurable f m) (hb : ∀ᵐ x ∂m, ‖f x‖ ≤ 1)
    (hin : eps n ≤ ‖avg m s f‖) {η : ℝ} (hη : 0 < η) :
    ∃ d, ∃ π : X →ₜ+ Torus d, Function.Surjective π ∧ ∃ F : Torus d → ℂ,
      Continuous F ∧ (∀ x, ‖F x‖ ≤ 1) ∧ eps (n+1) ≤ ‖avg (haar d) s F‖ ∧
      ∀ S : Finset (chars X), (∑ χ ∈ S, ‖coeff m (F ∘ π) χ‖^2) ≤
        2 * (∑ χ ∈ S, ‖coeff m f χ‖^2) + 4 * η := by
  have hε : 0 < min (eps (n+1) / (2:ℝ)^s) η := lt_min (div_pos (eps_pos _) (by positivity)) hη
  obtain ⟨d,π,hπ,F,hF,hbF,hl⟩ := torus_approx_l1 m hf hb hε
  have hp := push m (total_of_surj π hπ)
  let g := F ∘ π
  have hg : AEStronglyMeasurable g m := (hF.measurable.comp hp.measurable).aestronglyMeasurable
  have hc : ∀ᵐ x ∂m, ‖g x‖ ≤ 1 := Eventually.of_forall fun _ => hbF _
  refine ⟨d, π, hπ, F, hF, hbF, ?_, ?_⟩
  · have he := avg_dist_ae_of_integrable m s hf hg hb hc
      (compact_mean_integrable m s hf hb) (compact_mean_integrable m s hg hc)
    have ht : ‖avg m s f - avg m s g‖ ≤ eps (n+1) :=
      he.trans ((le_div_iff₀' (by positivity)).mp (hl.trans (min_le_left _ _)))
    have hu : eps (n+1) = eps n / 2 := by rw [eps,eps,pow_succ,div_div]
    rw [← pull_avg m hp hF.measurable]
    change _ ≤ ‖avg m s g‖
    linarith only [hu, hin, ht, norm_sub_norm_le (avg m s f) (avg m s g)]
  · intro S
    have hf₂ := MemLp.of_bound (p := 2) hf 1 hb
    have hg₂ := MemLp.of_bound (p := 2) hg 1 hc
    have hi := ((hf₂.integrable (by norm_num)).sub (hg₂.integrable (by norm_num))).norm
    have hd : (∫ x, ‖g x - f x‖^2 ∂m) ≤ 2 * η := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (hl.trans (min_le_right _ _))
        (show (0:ℝ) ≤ 2 by norm_num))
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (hi.const_mul 2) ?_
      filter_upwards [hb,hc] with x hx hy
      change ‖g x - f x‖^2 ≤ 2 * ‖f x - g x‖
      rw [norm_sub_rev, sq]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (by linarith only [hx,hy])) (norm_nonneg _)
    exact (stable m hf₂ hg₂ S).trans (add_le_add le_rfl (by linarith only [hd]))

end Dual

theorem compact_rank {s : ℕ}
    (h : ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → ∀ f : Torus d → ℂ,
      Continuous f → (∀ x, ‖f x‖ ≤ 1) → eps n ≤ ‖avg (haar d) s f‖ →
      ∃ W : Submodule ℚ (VecQ d), finrank ℚ W ≤ C*n^C ∧ eps (C*n) ≤ rationalMass f W) :
    CompactRank s := by
  obtain ⟨C,hC,H⟩ := h
  let b := C*2^C + (2*C+3)
  refine ⟨b, by unfold b; omega, ?_⟩
  intro n hn X _ _ _ _ _ _ _ _ m _ _ _ f hf hb hin
  let η := eps (C*(n+1))
  have hη : 0 < η := eps_pos _
  obtain ⟨d,π,hπ,F,hF,hbF,hU,hstable⟩ :=
    Dual.approx_mass m hf hb hin (show 0 < η/16 by positivity)
  obtain ⟨W,hW,hM⟩ := H (n := n+1) (by omega) F hF hbF hU
  obtain ⟨S,hS,hL⟩ := Dual.lift_mass m hπ (Dual.push m (Dual.total_of_surj π hπ))
    hF W ((half_lt_self hη).trans_le hM)
  refine ⟨S, (hS.trans hW).trans ?_, ?_⟩
  · calc
      _ ≤ C * (2*n)^C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = C * 2^C * n^C := by rw [mul_pow, mul_assoc]
      _ ≤ b*n^b := Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.pow_le_pow_right (by omega) (by unfold b; omega))
  · have hx : C*(n+1)+3 ≤ b*n := by
      have hh : (2*C+3)*n ≤ b*n := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      nlinarith only [hh, hn, Nat.mul_le_mul_left C hn]
    refine (eps_le hx).trans ?_
    have h₈ : eps (C*(n+1)+3) = η/8 := by unfold η eps; rw [pow_add,div_div]; norm_num
    linarith only [h₈,hL,hstable S]

#print axioms compact_rank
end Cyclic.Orders.Toral
end
