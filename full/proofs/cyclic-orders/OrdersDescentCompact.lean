import OrdersDescentTransfer
import OrdersTorus
import OrdersScale

/-!
# Fourier mass in all fixed orders on compact connected abelian groups

The constants precede the choice of group. No countability hypothesis is
placed on its topology. The subgroup is a finitely generated integral
submodule of the group of continuous characters.
-/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

theorem compact_dyadic (s : ℕ) (hs : 1 ≤ s) : CompactRank s :=
  compact_rank (dyadic_continuous s hs)

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]

def compactMass (m : Measure X) (f : X → ℂ) (Ξ : Submodule ℤ (chars X)) : ℝ :=
  ∑' χ : Ξ, ‖coeff m f χ.val‖^2

def compactU (m : Measure X) (s : ℕ) (f : X → ℂ) : ℝ :=
  ‖avg m s f‖ ^ ((2:ℝ)^s)⁻¹

omit [TopologicalSpace X] in
lemma compactU_pow (m : Measure X) (s : ℕ) (f : X → ℂ) :
    compactU m s f ^ (2^s) = ‖avg m s f‖ := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat,compactU] using
    Real.rpow_inv_natCast_pow (norm_nonneg (avg m s f)) (show (2:ℕ)^s ≠ 0 by positivity)

lemma compactMass_span [CompactSpace X] [BorelSpace X] [MeasurableAdd X]
    (m : Measure X) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]
    {f : X → ℂ} (hf : MemLp f 2 m) (S : Finset (chars X)) :
    (∑ χ ∈ S, ‖coeff m f χ‖^2) ≤
      compactMass m f (Submodule.span ℤ (S : Set (chars X))) := by
  let Ξ := Submodule.span ℤ (S : Set (chars X))
  let e : ↥S ↪ Ξ := ⟨fun x => ⟨x.val, Submodule.subset_span x.property⟩,
    fun u v h => Subtype.ext (show u.val = v.val from congrArg (fun z : Ξ => z.val) h)⟩
  have ht := (Dual.coeff_sum m hf).subtype (fun χ => χ ∈ Ξ)
  refine le_trans ?_ (ht.sum_le_tsum (univ.map e) (fun _ _ => sq_nonneg _))
  rw [sum_map, ← sum_attach]
  exact le_of_eq (sum_congr (by ext; simp) (fun _ _ => rfl))

theorem compact_connected (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {X : Type} [AddCommGroup X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [MeasurableSpace X] [BorelSpace X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant] [m.WeaklyRegular]
      (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ f : X → ℂ, AEStronglyMeasurable f m →
      (∀ᵐ x ∂m, ‖f x‖ ≤ 1) → δ ≤ compactU m s f →
      ∃ Ξ : Submodule ℤ (chars X), Module.Finite ℤ Ξ ∧ Module.Free ℤ Ξ ∧
        (finrank ℤ Ξ : ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧ (δ/2)^C ≤ compactMass m f Ξ := by
  obtain ⟨C,hC,H⟩ := compact_dyadic s hs
  obtain ⟨b,hb,B⟩ := Orders.scale C (2^s) hC (Nat.one_le_pow _ _ (by decide))
  refine ⟨b,hb,?_⟩
  intro X _ _ _ _ _ _ _ _ m _ _ _ δ hδ hδ' f hf h₁ hu
  obtain ⟨n,hn,he,hd,hl⟩ := B δ hδ hδ'
  have hi := (pow_le_pow_left₀ hδ.le hu (2^s)).trans_eq (compactU_pow m s f)
  obtain ⟨S,hr,hm⟩ := H hn m f hf h₁ (he.trans hi)
  have : Module.IsTorsionFree ℤ (chars X) := Dual.torsion_free
  let Ξ := Submodule.span ℤ (S : Set (chars X))
  have hfin : Module.Finite ℤ Ξ := Module.Finite.span_of_finite ℤ S.finite_toSet
  exact ⟨Ξ,hfin,inferInstance,(Nat.cast_le.mpr hr).trans hd,
    hl.trans (hm.trans (compactMass_span m (MemLp.of_bound hf 1 h₁) S))⟩

/-- Canonical Haar probability, with the full compact group as normalizing set. -/
abbrev compactHaar (X : Type) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :=
  Measure.addHaarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts X)

theorem connected_haar (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {X : Type} [AddCommGroup X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [MeasurableSpace X] [BorelSpace X]
      (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ f : X → ℂ, AEStronglyMeasurable f (compactHaar X) →
      (∀ᵐ x ∂compactHaar X, ‖f x‖ ≤ 1) → δ ≤ compactU (compactHaar X) s f →
      ∃ Ξ : Submodule ℤ (chars X), Module.Finite ℤ Ξ ∧ Module.Free ℤ Ξ ∧
        (finrank ℤ Ξ : ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧
        (δ/2)^C ≤ compactMass (compactHaar X) f Ξ := by
  obtain ⟨C,hC,H⟩ := compact_connected s hs
  refine ⟨C,hC,?_⟩
  intro X _ _ _ _ _ _ _ _
  have : IsProbabilityMeasure (compactHaar X) := ⟨Measure.addHaarMeasure_self
    (K₀ := (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts X))⟩
  exact H (compactHaar X)

#print axioms compact_dyadic
#print axioms compact_connected
#print axioms connected_haar
end Cyclic.Orders.Toral
end
