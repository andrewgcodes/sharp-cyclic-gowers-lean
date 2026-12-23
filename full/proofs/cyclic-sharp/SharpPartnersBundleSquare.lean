import SharpPartnersBundleMatrix

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal Matrix
namespace Cyclic.Sharp
set_option autoImplicit false
namespace Bundle
variable {k r n : ℕ} {G : Type} [AddCommGroup G] {τ : Z k →+ G}

open scoped InnerProductSpace
open Euclid MatrixCoeff

section Square
variable {X E : Type} [AddCommGroup X] [MeasurableSpace X]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [MeasurableAdd₂ X] [MeasurableNeg X] [MeasurableSingletonClass X]
variable {m : Measure X} [SFinite m] [m.IsAddLeftInvariant] [m.IsNegInvariant] {w : X → ℝ}

omit [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X] [MeasurableSingletonClass X]
  [SFinite m] [m.IsAddLeftInvariant] [m.IsNegInvariant] in
lemma square_integrable (hw : Measurable w) (hi : Integrable w m) (h0 : ∀ x, 0 ≤ w x)
    (h1 : ∀ x, w x ≤ 1) : Integrable (fun x => w x ^ 2) m :=
  hi.mono' (hw.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _),sq]
    exact mul_le_of_le_one_right (h0 x) (h1 x))

/-- Apply the Gram estimate under the squared density. Two scalar
Cauchy-Schwarz inequalities suffice to move the power to the overlap. -/
theorem coupling_sq (hw : Measurable w) (hi : Integrable w m) (h0 : ∀ x, 0 ≤ w x)
    (h1 : ∀ x, w x ≤ 1) (hm : (∫ x, w x ∂m) ≤ 1) (hs : eps n ≤ ∫ x, w x ^ 2 ∂m)
    (u : X → E) (hu : ∀ y, Measurable fun s => ⟪u s,y⟫_ℂ) (hb : ∀ x, ‖u x‖ ≤ 1)
    (he : ∀ x y, ‖⟪u x,u y⟫_ℂ‖^2 = w (x-y)) :
    Coupling (law m (fun x => w x^2)) (fourLaw m (fun x => w x^2)) (32*n) := by
  let v := fun x => w x^2
  have hv : Measurable v := hw.pow_const 2
  have hi' : Integrable v m := square_integrable hw hi h0 h1
  have h0' : ∀ x, 0 ≤ v x := fun _ => sq_nonneg _
  have hle : ∀ x, v x ≤ w x := fun x => by
    rw [show v x = w x ^ 2 from rfl, sq]
    exact mul_le_of_le_one_right (h0 x) (h1 x)
  have h1' : ∀ x, v x ≤ 1 := fun x => (hle x).trans (h1 x)
  have hm' := (integral_mono hi' hi hle).trans hm
  have hl := law_subprob hi h0 hm
  have hl' := law_subprob hi' h0' hm'
  let _ := finite_of_subprob hl
  let _ := finite_of_subprob hl'
  have hn : 0 ≤ eps n := by unfold eps; positivity
  have ht : eps n ^ 2 ≤ ∫ s, w s ∂law m v := by
    have hs' : eps n ≤ ∫ s, w s ∂law m w := by
      rw [law_integral hw h0]
      simpa only [sq] using hs
    refine (pow_le_pow_left₀ hn hs' 2).trans ((real_mean_sq hl hw h0 h1).trans_eq ?_)
    rw [law_integral hw h0,law_integral hv h0']
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  let ν := law m v
  have hprod : ν.prod ν Set.univ ≤ 1 := by
    rw [← Set.univ_prod_univ,Measure.prod_prod]
    exact mul_le_one' hl' hl'
  let f := fun q : X × X => w (q.2-q.1)
  have hf : Measurable f := hw.comp (measurable_snd.sub measurable_fst)
  have hmean := real_mean_sq hprod hf (fun _ => h0 _) (fun _ => h1 _)
  rw [integral_prod f (integrable_unit hf (fun _ => h0 _) (fun _ => h1 _)),
    integral_prod _ (integrable_unit (hf.pow_const 2) (fun _ => h0' _) (fun _ => h1' _))] at hmean
  have hgram := (pow_le_pow_left₀ (sq_nonneg _) ht 4).trans (matrix hl' hw h0 h1 hu hb he)
  have htri : ((eps n ^ 2)^4)^2 ≤ ∫ s, ∫ t, v (t-s) ∂ν ∂ν :=
    (pow_le_pow_left₀ (by positivity) hgram 2).trans hmean
  apply couple_of_mass hv hi' h0' h1' hm'
  apply le_trans _ (triangle_to_four hv hi' h0' h1' hm')
  rw [show eps (32*n) = (((eps n ^ 2)^4)^2)^2 by
    unfold eps
    rw [← pow_mul,← pow_mul,← pow_mul,div_pow,one_pow,← pow_mul,Nat.mul_comm 32]]
  exact pow_le_pow_left₀ (sq_nonneg _) htri 2

#print axioms coupling_sq
end Square

theorem matrix_capture_sq :
    ∃ C : ℕ, ∀ {k n : ℕ} {G : Type} [AddCommGroup G] [MeasurableSpace G]
      [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSingletonClass G]
      {τ : Z k →+ G} {m : Measure G} [SFinite m] [m.IsAddLeftInvariant] [m.IsNegInvariant]
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      {w : Bundle τ → ℝ},
      2 ≤ n → Measurable w → Integrable w (μ τ m) → (∀ x, 0 ≤ w x) →
      (∀ x, w x ≤ 1) → (∫ x, w x ∂μ τ m) ≤ 1 → eps n ≤ (∫ x, w x^2 ∂μ τ m) →
      ∀ u : Bundle τ → E, (∀ y, Measurable fun s => ⟪u s,y⟫_ℂ) → (∀ x, ‖u x‖ ≤ 1) →
      (∀ x y, ‖⟪u x,u y⟫_ℂ‖^2 = w (x-y)) →
      (∀ {r : ℕ} (g : G →+ Z r) (P : Matrix (Fin r) (Fin k) ℤ),
        Measurable g → Function.Surjective g → (∀ z, g (τ z) = P *ᵥ z) → P.rank ≤ C*n) ∧
      (∀ {r : ℕ} (g : G →+ Z r), Measurable g → (∀ z, g (τ z) = 0) →
        ∃ W : Finset (Z r), rank W ≤ 4567104*n ∧
          eps (4567104*n) ≤ ∫ x in {x : Bundle τ | g x.label ∈ W}, w x^2 ∂μ τ m) := by
  obtain ⟨C,hC⟩ := rank_bound
  refine ⟨C*32,?_⟩
  intro k n G _ _ _ _ _ τ m _ _ _ E _ _ _ w hn hw hi h₀ h₁ hm hs u hu hb he
  have hc := coupling_sq hw hi h₀ h₁ hm hs u hu hb he
  have hn' : 2 ≤ 32*n := by omega
  constructor
  · intro r g P hg hsur h
    rw [mul_assoc]
    exact hC hn' (withDensity_absolutelyContinuous _ _) hc g P hg hsur h
  · intro r g hg h
    have hd := measurable_direct τ g h hg
    obtain ⟨W,hW,hv⟩ := hc.discrete_map hn' _ hd
    rw [← mul_assoc] at hW hv
    rw [law,withDensity_apply _ (hd W.measurableSet),
      ← ofReal_integral_eq_lintegral_ofReal (square_integrable hw hi h₀ h₁).integrableOn (ae_of_all _ (fun _ => sq_nonneg _)),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => sq_nonneg _))] at hv
    exact ⟨W,hW,hv⟩

#print axioms matrix_capture_sq

end Bundle
end Cyclic.Sharp
end
