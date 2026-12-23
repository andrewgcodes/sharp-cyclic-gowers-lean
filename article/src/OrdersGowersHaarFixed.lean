import OrdersGowersHaarOrbit
import OrdersPartnersAverage

/-! Split estimates for opposite faces of a Haar cube. The fixed
displacements act on the left, independently of the cube being averaged. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


variable (i : Fin (a+1)) {A B : (Vertex a → G.Space) → ℂ}

instance displacements_secondCountable : SecondCountableTopology (G.displacements i) :=
  (G.displacements_closed i).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology

lemma cut_integral (hA : Measurable A) (hB : Measurable B) :
    (∫ p, A p.1 * conj (B p.2) ∂G.faceLaw i) =
    ∫ x, A (side₀ i x) * conj (B (side₁ i x)) ∂G.haarCubes (a+1) := by
  have hm : Measurable (fun p : (Vertex a → G.Space) × (Vertex a → G.Space) =>
      A p.1 * conj (B p.2)) := (hA.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (hB.comp measurable_snd))
  exact integral_map (G.cutFaces_preserving i).measurable.aemeasurable hm.aestronglyMeasurable

theorem fixed_displacement_memLp (hA : Measurable A) (hB : Measurable B)
    (ha : MemLp A 2 (G.haarCubes a)) (hb : MemLp B 2 (G.haarCubes a)) {δ : ℝ}
    (h : ∀ c, G.Shifted a c →
      ‖∫ y, A y * conj (B (fun w => G.leftAction (c w) (y w))) ∂G.haarCubes a‖ ≤ δ) :
    ‖∫ x, A (side₀ i x) * conj (B (side₁ i x)) ∂G.haarCubes (a+1)‖ ≤ δ := by
  rw [← G.cut_integral i hA hB]
  exact (G.faces i).fixed_memLp ha hb fun g => h _ (G.displacement_shifted i g)

theorem fixed_displacement (hA : Continuous A) (hB : Continuous B) {δ : ℝ}
    (h : ∀ c, G.Shifted a c →
      ‖∫ y, A y * conj (B (fun w => G.leftAction (c w) (y w))) ∂G.haarCubes a‖ ≤ δ) :
    ‖∫ x, A (side₀ i x) * conj (B (side₁ i x)) ∂G.haarCubes (a+1)‖ ≤ δ :=
  G.fixed_displacement_memLp i hA.measurable hB.measurable
    (FaceLaw.memLp_of_cont hA) (FaceLaw.memLp_of_cont hB) h

theorem split_cs_memLp (hA : Measurable A) (hB : Measurable B)
    (ha : MemLp A 2 (G.haarCubes a)) (hb : MemLp B 2 (G.haarCubes a)) :
    ‖∫ x, A (side₀ i x) * conj (B (side₁ i x)) ∂G.haarCubes (a+1)‖ ^ 2 ≤
      ‖∫ x, A (side₀ i x) * conj (A (side₁ i x)) ∂G.haarCubes (a+1)‖ *
      ‖∫ x, B (side₀ i x) * conj (B (side₁ i x)) ∂G.haarCubes (a+1)‖ := by
  rw [← G.cut_integral i hA hB,← G.cut_integral i hA hA,← G.cut_integral i hB hB]
  exact (G.faces i).cs_memLp ha hb

theorem split_diag_memLp (hA : Measurable A) (ha : MemLp A 2 (G.haarCubes a)) :
    (∫ x, A (side₀ i x) * conj (A (side₁ i x)) ∂G.haarCubes (a+1)) =
      ↑‖∫ x, A (side₀ i x) * conj (A (side₁ i x)) ∂G.haarCubes (a+1)‖ := by
  rw [← G.cut_integral i hA hA]
  exact (G.faces i).diag_memLp ha

#print axioms fixed_displacement
#print axioms split_cs_memLp
#print axioms split_diag_memLp

end Cyclic.Orders.Nil.Model
end
