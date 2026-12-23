import OrdersPromoteExactFourPrepare

/-! Retain a common fibre using only the exposed signed sum. Its
definition is independent of all the individual witnesses. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset Balls
open scoped Classical Pointwise
set_option autoImplicit false
variable {G L I : Type} [AddCommGroup G] [AddCommGroup L]
  {r R a b J q d e : ℕ} {P : Finset I} {V Z : Set G} {S : Finset L}
  {M : L →+ (I → G)} {μ : Law ↥S}

def VisibleSupport (r : ℕ) (μ : Law ↥S) (ok : Tree (↥S) (depth r) → Prop)
    (z : L) (ν : Law ↥S) : Prop :=
  ∀ i, 0 < ν.mass i → ∃ w, 0 < (powerLaw μ (depth r)).mass w ∧ ok w ∧
    visible (depth r) w = z ∧ first (depth r) w = i

lemma Step.restrict (h : Step r R a b J q d e) (hv : SymmZero V) (hp : P.Nonempty)
    (hi : Invariant M P V μ a J) (hz : SymmZero Z) (hsub : V ⊆ Z)
    {z : L} {ν : Law ↥S} (hs : VisibleSupport r μ (good M P Z b J r) z ν) :
    ∃ P' ⊆ P, P'.Nonempty ∧ P.card ≤ 2^(testBits r J)*P'.card ∧
      Invariant M P' (sums 2 Z) ν b (J/2) := by
  have hcov : HalvingCover (deltas (M z) P) (sums (2^depth r) Z) (testBits r J) := by
    obtain ⟨x,hx,_⟩ := ν.low_value (fun _ => 0) 1 (by simp)
    obtain ⟨w,hw,_,rfl,_⟩ := hs x hx
    apply visible_cover M hp w
    intro i
    have hle : 1 ≤ a := by have := h.alphabet; omega
    exact (hi.cover hv hsub _ (leaf_supported hw i)).mono
      (sums_single (deltas_symm _ hp).1 hle) Set.Subset.rfl le_rfl
  obtain ⟨Q,hq,hQ,hsize,hsmall⟩ := shrink hp (hz.iter _) hcov
  refine ⟨Q,hq,hQ,hsize,?_⟩
  intro i hmass
  obtain ⟨w,_,hg,he,hf⟩ := hs i hmass
  rw [← hf]
  rw [← he] at hsmall
  exact (cost_mono ((sums_finite (deltas_finite _ _) _).inter_of_left _) (sums_null hz.1 _)
    (in_pool M hp hq w hsmall) Set.Subset.rfl).trans hg

theorem Step.advance (h : Step r R a b J q d e) (hv : SymmZero V) (hp : P.Nonempty)
    (hi : Invariant M P V μ a J) :
    ∃ ok : Tree (↥S) (depth r) → Prop,
      (powerLaw μ (depth r)).probability (fun w => ¬ok w) ≤ failure r ∧
      ∀ z ν, VisibleSupport r μ ok z ν →
        ∃ Q ⊆ P, Q.Nonempty ∧ P.card ≤ 2^(testBits r J)*Q.card ∧
          ∃ Z : Set G, SymmZero Z ∧
          Trace R (updates r*e+1) (updates r*fee r d J) Z V ∧
          Invariant M Q Z ν b (J/2) := by
  obtain ⟨Z,hz,hv',htr,ht⟩ := h.prepare hv hp hi
  refine ⟨_,h.success hv hp hi hz hv' ht,?_⟩
  intro z ν hs
  obtain ⟨Q,hQ,hq,hsize,hsmall⟩ := h.restrict hv hp hi hz hv' hs
  exact ⟨Q,hQ,hq,hsize,sums 2 Z,hz.iter _,htr.dilate 1,hsmall⟩

#print axioms Step.advance
end Cyclic.Orders.NearFour.Exact.Halve
end
