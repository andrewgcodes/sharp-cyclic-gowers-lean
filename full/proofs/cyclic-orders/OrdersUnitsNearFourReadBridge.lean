import OrdersUnitsNearFourReadIdentity

/-! The same gap radius and the same slopes work for all tested
quadruples. After fitting those slopes, use a single lift of the
combined error for each pair. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope.WordRead
open Denom.Exact (IBox)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

def Assembly : Prop :=
  ∀ {r m n D : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)}
    {M : Fin m → ℕ}, (∀ i, 1 ≤ M i) →
    ∀ {l : Fin m → ℤ}, (∀ i, (l i).natAbs ≤ M i) →
    ∀ {X q : ℝ}, 0 ≤ X → ∀ (H : Fin m → ℝ) (A C : Fin m → Y r),
      IBox n U q →
      (∀ i, Small U W (2*(2:ℝ)^n) ((H i,0)-(l i).natAbs • A i)) →
      (∀ i, Small U W (X/M i) (D • A i - C i)) →
      Small U W (radius D m ((2:ℝ)^n) X)
        (D • (q,(0 : Vec r)) + ∑ i, (D • ((l i).sign • ((H i,0) - (l i).natAbs • A i)) +
          l i • (D • A i - C i)))

theorem bridge (hm : MetricLift) (hs : Interval) (hw : Assembly) : Words := by
  intro A hA
  obtain ⟨b,hb,fit⟩ := hm (A+5) (by omega)
  have hc : b ≤ exponent A b := by unfold exponent;omega
  refine ⟨exponent A b,hb.trans hc,fun n hn => ?_⟩
  obtain ⟨R,hfit⟩ := fit n hn
  refine ⟨R,?_⟩
  intro p _ hp r m s hr hm' U M hM S f hf₀ hf hg D₀ hD₀ F Y₀ B E hE
  obtain ⟨W,hgap⟩ := gap U (by positivity : (0:ℝ) ≤ 2^((A+5)*n))
  obtain ⟨a,hint,hquad⟩ := hs (interval_scale A hn) hgap M hM S f hf₀ hf
  have hexp : A*n ≤ (A+5)*n := Nat.mul_le_mul_right _ (by omega)
  have hexp' := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
  have hpr : eps ((A+5)*n) ≤ Cube.pr (fun q => Quad S q ∧
      ∀ i, Small U W ((2:ℝ)^((A+5)*n)/M i) (alt4 a q i)) := by
    refine ((eps_le hexp).trans hg).trans (Cube.pr_mono ?_)
    intro q hq
    refine ⟨hq.1,fun i => ?_⟩
    obtain ⟨z,hz,hrest⟩ := hquad q hq.1 hq.2 i
    refine ⟨z,hz.trans ?_,hrest⟩
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by norm_num : (9:ℝ) ≤ 32) (by positivity)).trans
        (interval_scale A hn)) (Nat.cast_nonneg _)
  obtain ⟨T,hT,hdens,D,hD,hD',d,Z,hZ,c,L,hh⟩ :=
    hfit hp (hr.trans hexp') (hm'.trans hexp') U W hgap M hM S a hpr
  have hbn : b*n ≤ exponent A b*n := Nat.mul_le_mul_right _ hc
  let scale := (D:ℝ)*D₀
  have hscale : scale ≠ 0 := by unfold scale;positivity
  refine ⟨T,hT,(eps_le hbn).trans hdens,d,Z,extend_lifts hZ hbn,
    coefficients U scale,main B c L scale,residue B c L,?_⟩
  intro t ht x y hxy
  obtain ⟨l,hl,he,hbox⟩ := hE t (hT t ht) x y hxy
  refine finish B c L (Z t) (Y₀ x - Y₀ y) hgap hscale (cost_bound hn hr hm' hD') ?_
  unfold scale
  rw [identity _ _ _ _ _ he D D₀ _ (fun i => f t i (l i).natAbs) (a t)]
  exact hw hM hl (by positivity) _ _ (fun i => c i + L (Z t) i) hbox
    (fun i => hint t (hT t ht) i _ (hl i)) (hh t ht)

#print axioms bridge
end Cyclic.Orders.NearFour.Slope.WordRead
end
