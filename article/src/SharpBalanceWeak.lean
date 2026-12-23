import SharpBalanceMenu
import SharpBalanceCover
import CyclicInverse

/-! The weak inverse input is needed only at one fixed threshold at
a time. A finite family of readouts suffices uniformly over all periods. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ}

def FiniteModels : Prop :=
  ∀ d : ℕ, Set.Finite {G : Model d | G.PresentationHeight 2}

def Weak : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ (η : ℝ) (S : Finset Entry), 0 < η ∧
    ∀ (p : ℕ) [NeZero p] (f : ZMod p → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
      ∃ A ∈ S, ∃ g : Cycle A.model p, η ≤ ‖Regular.pairing f (A.term g)‖

lemma entry_net (G : Model d) (ε : ℝ) (he : 0 < ε) :
    ∃ S : Finset Entry, ∀ (p : ℕ) [NeZero p] (a : Vec d), G.Linear p a →
      ∀ F : Regular.Readout G, (∀ x, ‖F x‖ ≤ 1) → LipschitzWith 1 F →
      ∃ B ∈ S, ∃ g : Cycle B.model p, ∀ x : ZMod p,
        ‖F (G.project (G.orbit a x)) - conj (B.term g x)‖ ≤ ε := by
  obtain ⟨T,ht,hT⟩ := finite_cover (X := G.Space) he
  let A : ↥T → Entry := fun t => ⟨d,G,⟨fun x => conj (t.val x),
    Complex.continuous_conj.comp t.val.continuous⟩,fun x => by
      change ‖conj _‖ ≤ 1
      rw [Complex.norm_conj]
      exact ht _ t.property _⟩
  refine ⟨T.attach.image A,?_⟩
  intro p _ a ha F hf hl
  obtain ⟨v,hv,ht'⟩ := hT F hf hl
  obtain ⟨g,hg⟩ := cycle_of_linear ha
  refine ⟨A ⟨v,hv⟩,mem_image_of_mem _ (mem_attach ..),g,fun x => ?_⟩
  change ‖F _ - conj (conj (v (G.project (g.rep x))))‖ ≤ ε
  rw [Complex.conj_conj,G.project_eq.mpr (hg x)]
  exact ht' _

lemma target_menu (hm : FiniteModels) (D : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ S : Finset Entry, ∀ (p : ℕ) [NeZero p] (f : ZMod p → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → Target D η f →
        ∃ A ∈ S, ∃ g : Cycle A.model p, η/2 ≤ ‖Regular.pairing f (A.term g)‖ := by
  choose S hS using fun {d : ℕ} (G : Model d) => entry_net G (η/2) (by positivity)
  refine ⟨(range (D+1)).biUnion fun d => (hm d).toFinset.biUnion (@S d),?_⟩
  intro p _ f hf h
  obtain ⟨d,hd,G,_,hh,a,ha,F,A,L,hA,hL,hs,hF,hc⟩ := h
  obtain ⟨u,hu,hb,hl⟩ := hF.quotient hL
  have hu' : ∀ x, ‖u x‖ ≤ 1 := fun x => (hb x).trans (by linarith)
  have hl' : LipschitzWith 1 u := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    exact (hl.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (by change L ≤ (1:ℝ);linarith) dist_nonneg)
  obtain ⟨B,hB,g,hg⟩ := hS G p a ha ⟨u,hl.continuous⟩ hu' hl'
  refine ⟨B,mem_biUnion.mpr ⟨d,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨G, (hm d).mem_toFinset.mpr hh,hB⟩⟩,g,?_⟩
  let z := 𝔼 x, f x * F (G.orbit a x)
  have he' : ‖z - Regular.pairing f (B.term g)‖ ≤ η/2 := by
    rw [show z = _ from rfl,Regular.pairing,← expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply expect_le univ_nonempty
    intro x _
    rw [← mul_sub,norm_mul,← hu]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (hg x)
  change η ≤ ‖z‖ at hc
  linarith [norm_sub_norm_le z (Regular.pairing f (B.term g))]

theorem weak_of_finite (hm : FiniteModels) : Weak := by
  obtain ⟨C,hC⟩ := Cyclic.inverse
  intro δ hδ hu
  let D := ⌈(C:ℝ)*(Real.logb 2 (2/δ))^C⌉₊
  have he : 0 < (δ/2)^C := by positivity
  obtain ⟨S,hS⟩ := target_menu hm D he
  refine ⟨_,S,half_pos he,?_⟩
  intro p _ f hf h
  obtain ⟨t,ht,hw⟩ := hC p δ hδ hu f hf h
  have hle : t ≤ D := Nat.cast_le (α := ℝ) |>.mp (ht.trans (Nat.le_ceil _))
  exact hS p f hf (hw.mono hle le_rfl)

#print axioms weak_of_finite
end Cyclic.Sharp.Balance
end
