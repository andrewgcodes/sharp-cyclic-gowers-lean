import OrdersPartnersCrossDefs
import OrdersGowersDerivs
import SharpNetworkGCSIntegration

noncomputable section
namespace Cyclic.Orders.Nil
open Finset Sharp MeasureTheory UnitAddTorus Filter
open scoped Classical BigOperators ComplexConjugate Matrix
set_option autoImplicit false

variable {s : ℕ} {f : Torus s → ℂ} {D : ℝ}

lemma cube_two {A : Type} [AddCommGroup A] (u : A → ℂ) (a b x : A) :
    Gowers.cube (fun _ : Finset (Fin 2) => u) ![a,b] x =
      Gowers.delta b (Gowers.delta a u) x := by
  have he : ![a,b] = Fin.cons a (Fin.cons b (fun _ : Fin 0 => 0)) := by
    funext i; fin_cases i <;> rfl
  rw [he,← Gowers.cube_delta,← Gowers.cube_delta,Gowers.cube_zero]

lemma torus_two_iterated (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ D) :
    Toral.avg (haar s) 2 f =
      ∫ a, ∫ b, ∫ x, Gowers.delta b (Gowers.delta a f) x ∂haar s ∂haar s ∂haar s := by
  let F := fun h : Toral.Args 2 (Torus s) => ∫ x, Toral.derivs f h x ∂haar s
  have hi : Integrable F (Toral.law (haar s) 2) := by
    have hm := (Toral.derivs_measurable 2 hf).stronglyMeasurable.integral_prod_right (ν := haar s)
    refine Integrable.of_bound hm.aestronglyMeasurable (∏ _ : Word 2, D)
      (Eventually.of_forall fun h => ?_)
    apply (norm_integral_le_of_norm_le_const (C := ∏ _ : Word 2, D) ?_).trans
    · simp
    refine Eventually.of_forall fun x => ?_
    rw [Toral.derivs,Gowers.cube,norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun w _ => by rw [Gowers.norm_twist]; exact hb _)
  change (∫ h, F h ∂Toral.law (haar s) 2) = _
  refine (Twist.Reflection.integral_two F hi).trans ?_
  simp only [F,Toral.derivs,cube_two]

theorem torus_fourth (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ D) :
    Toral.avg (haar s) 2 f = ↑(∑' l, ‖mFourierCoeff f l‖^4) := by
  rw [torus_two_iterated hf hb,(Twist.fourth_moment hf hb).tsum_eq,← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [← Twist.ac_square hf hb a]
  simp only [Gowers.delta,map_mul,Complex.conj_conj]

theorem torus_fourth_norm (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ D) :
    ‖Toral.avg (haar s) 2 f‖ = ∑' l, ‖mFourierCoeff f l‖^4 := by
  rw [torus_fourth hf hb,Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ => by positivity)]

#print axioms torus_fourth
#print axioms torus_fourth_norm

end Cyclic.Orders.Nil
end
