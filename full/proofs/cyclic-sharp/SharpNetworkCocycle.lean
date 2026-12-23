import SharpNetworkCocycleAdd
import SharpLinkPacket

/-! The dual cocycle on a primitive subtorus. Choose characters only
on a basis, where their integral projections are the skew columns.
Additive extension preserves the phases on label differences, and the
translation back to the support coset costs one constant unit scalar. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord MeasureTheory Finset
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d s : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))
variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)} (l₀ : MidFreq G)

namespace Cocycle

variable (i : Primitive (count G 1) s) (hi : i.K ≤ (Mrat G χ).ker)

lemma basis_character (hT : Radical G χ W (realSpace i.K)) (j : Fin s) :
    ∃ ξ : Ext.Dual (M G χ),
      dualProjection G χ i hi ξ = (-skewMatrix G χ l₀ i hi) *ᵥ Pi.single j 1 ∧
      ∀ x : Cover G, Gowers.e (exponent G χ U l₀ (i.re (realZ (Pi.single j 1))) x) =
        Ext.char ξ (Ext.lift (M G χ) x) := by
  have hz : realZ (i.iz (Pi.single j 1)) ∈ realSpace i.K := by
    rw [← i.cast]
    exact in_torus G i _
  obtain ⟨k,hk,h⟩ := char_period G χ U l₀ hT hz
  rw [← i.cast,unitZ] at hk
  refine ⟨_,projected_column G χ l₀ i hi j hk (theta G (realZ (i.iz (Pi.single j 1)))),?_⟩
  rw [i.cast]
  exact h

theorem make (hT : Radical G χ W (realSpace i.K)) :
    ∃ τ : Z s →+ Ext.Dual (M G χ),
      (∀ n, dualProjection G χ i hi (τ n) = (-skewMatrix G χ l₀ i hi) *ᵥ n) ∧
      ∀ n, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : Cover G, coset G W l₀ x.2 →
        Gowers.e (exponent G χ U l₀ (i.re (realZ n)) x) = c * Ext.char (τ n) (Ext.lift (M G χ) x) := by
  choose ξ hproj hchar using basis_character G χ U l₀ i hi hT
  let τ := linearize ξ
  refine ⟨τ,linearize_proj ξ _ _ hproj,fun n => scalar G χ U l₀ i τ n ?_⟩
  intro x hx
  let F := fun u : Z s => Gowers.e (exponent G χ U l₀ (i.re (realZ u)) x)
  let H := fun u : Z s => Ext.char (τ u) (Ext.lift (M G χ) x)
  refine agree F H (exponential_add G χ U l₀ i hT hx) ?_ (fun _ => Twist.phase_norm _) ?_ ?_ n
  · intro a b
    simp only [H,map_add,Ext.char_add_left]
  · have hz : realZ (0 : Z s) = 0 := Split.cast_zero
    simp [F,H,hz,exponent_eq,← Clinear_apply]
  · intro j
    rw [show H (Pi.single j 1) = Ext.char (ξ j) (Ext.lift (M G χ) x) by
      simp only [H,τ,linearize_one]]
    exact hchar j x

#print axioms make
end Cocycle

theorem dual_cocycle {f : Regular.Readout G} {N : ℕ} (p : Packet G f χ U N)
    (i : Primitive (count G 1) s) (hT : Radical G χ p.span (realSpace i.K))
    (hi : i.K ≤ (Mrat G χ).ker) :
    ∃ (τ : Z s →+ Ext.Dual (M G χ)) (g : Ext.Dual (M G χ) →+ Z s),
      Measurable g ∧ Function.Surjective g ∧ (∀ ξ, g ξ = i.dual ξ.label) ∧
      (∀ n, g (τ n) = (-skewMatrix G χ p.origin i hi) *ᵥ n) ∧
      ∀ n, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : Cover G, coset G p.span p.origin x.2 →
        Gowers.e (gaugeForm G χ U p.origin x.1 (i.re (realZ n)) -
          passiveLinear G χ U p.origin (i.re (realZ n)) x) =
            c * Ext.char (τ n) (Ext.lift (M G χ) x) := by
  obtain ⟨τ,hτ,hc⟩ := Cocycle.make G χ U p.origin i hi hT
  exact ⟨τ,dualProjection G χ i hi,dualProjection_measurable G χ i hi,
    dualProjection_surjective G χ i hi,fun _ => rfl,hτ,hc⟩

#print axioms dual_cocycle
end Cyclic.Sharp.Vertical
end
