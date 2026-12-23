import SharpPartnersBundleProjection
import SharpNetworkProjectionReal

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal Matrix
namespace Cyclic.Sharp
set_option autoImplicit false
namespace Bundle
variable {k r n : ℕ} {G : Type} [AddCommGroup G] {τ : Z k →+ G}

open Euclid

/-- A twisted bundle whose secondary labels project onto a full integer
lattice has a Euclidean quotient of dimension rank P. -/
theorem euclid_surj (τ : Z k →+ G) [MeasurableSpace G] (g : G →+ Z r)
    (P : Matrix (Fin r) (Fin k) ℤ) (hm : Measurable g) (hs : Function.Surjective g)
    (h : ∀ z, g (τ z) = P *ᵥ z) :
    ∃ f : Bundle τ →+ E P.rank, Measurable f ∧ Function.Surjective f := by
  obtain ⟨u,hu,hsu⟩ := Ext.euclid_surj P
  exact ⟨u.comp (projection τ g P h),hu.comp (measurable_projection τ g P h hm),
    hsu.comp (projection_surjective τ g P h hs)⟩

/-- The Euclidean rank bound applies even if Haar pushforward is not
locally finite. It is applied only to the projected probability law. -/
theorem rank_bound :
    ∃ C : ℕ, ∀ {k r n : ℕ} {G : Type} [AddCommGroup G] [MeasurableSpace G]
      [MeasurableAdd₂ G] [MeasurableNeg G] {τ : Z k →+ G} {m : Measure G}
      [SFinite m] [m.IsAddLeftInvariant]
      {σ : Measure (Bundle τ)} {ν : Measure (Four (Bundle τ))},
      2 ≤ n → σ ≪ μ τ m → Coupling σ ν n →
      ∀ (g : G →+ Z r) (P : Matrix (Fin r) (Fin k) ℤ),
      Measurable g → Function.Surjective g → (∀ z, g (τ z) = P *ᵥ z) → P.rank ≤ C*n := by
  obtain ⟨C,hC⟩ := Euclid.ac_rank
  refine ⟨C,?_⟩
  intro k r n G _ _ _ _ τ m _ _ σ ν hn ha hc g P hm hs h
  obtain ⟨f,hf,hfs⟩ := euclid_surj τ g P hm hs h
  exact hC hn _ _ (Euclid.ac_projection ha f hf hfs) (hc.map f hf)

/-- For a map killing the cocycle, the original coupling descends to
the discrete frequency group without changing its mass parameter. -/
theorem direct_coupling [MeasurableSpace G]
    {σ : Measure (Bundle τ)} {ν : Measure (Four (Bundle τ))}
    (hc : Coupling σ ν n) (g : G →+ Z r) (hm : Measurable g)
    (h : ∀ z, g (τ z) = 0) :
    Coupling (σ.map (direct τ g h)) (ν.map (map4 (direct τ g h))) n :=
  hc.map _ (measurable_direct τ g h hm)

#print axioms rank_bound
#print axioms direct_coupling

end Bundle
end Cyclic.Sharp
end
