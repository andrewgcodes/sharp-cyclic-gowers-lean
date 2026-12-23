import OrdersPartnersSelect
import OrdersCoordPower

noncomputable section
namespace Cyclic.Orders.Toral
open Finset Sharp MeasureTheory Filter
open scoped Classical BigOperators ENNReal
set_option autoImplicit false

namespace Selection

variable {A K : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
variable {P : A → K → ℝ} {δ : ℝ} {n : ℕ}

/-- The labels need not vary continuously in the parameters. Once
the good event is found, each of its points contributes to the
integral of the sum over the captured frequencies. -/
theorem mass [MeasurableSpace K] [MeasurableSingletonClass K]
    (hp : ∀ k, Measurable (fun x => P x k)) (h₀ : ∀ x k, 0 ≤ P x k)
    (hs : ∀ x, Summable (P x)) (hb : ∀ x, ∑' k, P x k ≤ 1)
    {E : A → Prop} {γ : A → K}
    (he : MeasurableSet {x | E x}) (hg : Measurable γ) (hd : 0 ≤ δ)
    (hsel : ∀ x, E x → δ ≤ P x (γ x)) (W : Finset K) :
    μ.real {x | E x ∧ γ x ∈ W} * δ ≤ ∫ x, ∑ k ∈ W, P x k ∂μ := by
  let S := {x | E x ∧ γ x ∈ W}
  have hS : MeasurableSet S := he.inter (hg W.measurableSet)
  have hi (k : K) : Integrable (fun x => P x k) μ := by
    apply Integrable.of_bound (hp k).aestronglyMeasurable 1
    exact ae_of_all μ fun x => by
      rw [Real.norm_of_nonneg (h₀ x k)]
      exact coord_le (h₀ x) (hs x) (hb x) k
  have hi' : Integrable (fun x => ∑ k ∈ W, P x k) μ :=
    integrable_finsetSum W (fun k _ => hi k)
  change μ.real S * δ ≤ _
  rw [← smul_eq_mul,← integral_indicator_const δ hS]
  refine integral_mono_of_nonneg (ae_of_all μ fun _ => Set.indicator_nonneg (fun _ _ => hd) _)
    hi' (ae_of_all μ fun x => ?_)
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact (hsel x hx.1).trans (single_le_sum (f := P x) (fun k _ => h₀ x k) hx.2)
  rw [Set.indicator_of_notMem hx]
  exact sum_nonneg fun k _ => h₀ x k

lemma rank_scale {C n : ℕ} (hn : 2 ≤ n) :
    C * (2*n)^C ≤ (2*C+2) * n^(2*C+2) := by
  apply Nat.mul_le_mul (by omega)
  calc
    _ ≤ (n^2)^C := Nat.pow_le_pow_left (by rw [sq]; exact Nat.mul_le_mul_right _ hn) _
    _ = n^(2*C) := (pow_mul _ _ _).symm
    _ ≤ n^(2*C+2) := Nat.pow_le_pow_right (by omega) (by omega)

lemma mass_scale (C n : ℕ) : eps ((2*C+2)*n) = eps (C*(2*n)) * eps (2*n) := by
  rw [show (2*C+2)*n = C*(2*n)+2*n by ring]
  simp only [eps,pow_add,one_div,mul_inv]

#print axioms mass
end Selection

variable {J n t : ℕ} {X : Type} [AddCommGroup X] [MeasurableSpace X]
    [MeasurableAdd₂ X] (m : Measure X) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]
    (i : Torus t →+ X) (hi : Measurable i) {F : Args J X → X → ℂ}

include hi in
theorem Family.select (hF : Family F) (hn : 2 ≤ n) (h : eps n ≤ squares m i F) :
    ∃ (E : Args J X → Prop) (γ : Args J X → Z t), MeasurableSet {x | E x} ∧ Measurable γ ∧
      (Set.range γ).Finite ∧ eps (2*n) ≤ (law m J).real {x | E x} ∧
      ∀ x, E x → eps (2*n) ≤ power m i (F x) (γ x) :=
  Selection.select (P := fun x => power m i (F x)) hn (measurable_power m i hi hF.meas)
    (fun a => power_nonneg m i (F a))
    (fun a => power_summable m i hi hF.meas.of_uncurry_left (hF.unit a))
    (fun a => power_bound m i hi hF.meas.of_uncurry_left (hF.unit a)) h

include hi in
theorem Family.from_labels (hF : Family F) {E : Args J X → Prop} {γ : Args J X → Z t}
    (he : MeasurableSet {x | E x}) (hg : Measurable γ)
    (hsel : ∀ x, E x → eps (2*n) ≤ power m i (F x) (γ x)) (W : Finset (Z t))
    {C : ℕ} (hl : eps (C*(2*n)) ≤ (law m J).real {x | E x ∧ γ x ∈ W}) :
    eps ((2*C+2)*n) ≤ ∫ a, ∑ k ∈ W, power m i (F a) k ∂law m J := by
  have hd := (Selection.dyadic_pos (2*n)).le
  rw [Selection.mass_scale]
  exact (mul_le_mul_of_nonneg_right hl hd).trans
    (Selection.mass (P := fun x => power m i (F x)) (measurable_power m i hi hF.meas)
      (fun a => power_nonneg m i (F a))
      (fun a => power_summable m i hi hF.meas.of_uncurry_left (hF.unit a))
      (fun a => power_bound m i hi hF.meas.of_uncurry_left (hF.unit a)) he hg hd hsel W)

#print axioms Family.select
#print axioms Family.from_labels

end Cyclic.Orders.Toral
end
