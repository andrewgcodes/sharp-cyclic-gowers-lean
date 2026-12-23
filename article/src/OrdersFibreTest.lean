import OrdersFibreDefs

/-! Budget extension, conjugation and affine pullbacks of polynomial tests. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Gowers Gowers.Glue
open scoped ComplexConjugate
set_option autoImplicit false

variable {k A B : ℕ} {H K : Type} [AddCommGroup H] [AddCommGroup K] {f : H → ℂ}
  {p s u : ℕ} [NeZero p] {ρ : DistFn p s}

lemma Test.mono (hf : Test k A f) (h : A ≤ B) : Test k B f := by
  obtain ⟨d,hd,G,hk,hG,g,hg,F,hF,he⟩ := hf
  refine ⟨d,hd.trans h,G,hk,hG.mono (two_pow_real h),g,hg,F,⟨hF.1,?_⟩,he⟩
  intro x y
  exact (hF.2 x y).trans (mul_le_mul_of_nonneg_right (two_pow_real h) (G.dist_nonneg x y))

lemma Test.conj (hf : Test k A f) : Test k A (fun x => conj (f x)) := by
  obtain ⟨d,hd,G,hk,hG,g,hg,F,hF,he⟩ := hf
  refine ⟨d,hd,G,hk,hG,g,hg,fun x => conj (F x),⟨?_,?_⟩,fun x => congrArg (starRingEnd ℂ) (he x)⟩
  · simpa only [Complex.norm_conj] using hF.1
  · intro x y
    rw [← map_sub,Complex.norm_conj]
    exact hF.2 x y

lemma Test.restrict (hf : Test k A f) (φ : K →+ H) (b : H) :
    Test k A (fun x => f (b + φ x)) := by
  obtain ⟨d,hd,G,hk,hG,g,hg,F,hF,he⟩ := hf
  exact ⟨d,hd,G,hk,hG,_,hg.comp_add φ b,F,hF,fun x => he _⟩

lemma Test.bdd (hf : Test k A f) : Bdd f := by
  obtain ⟨_,_,_,_,_,_,_,_,hF,he⟩ := hf
  intro x
  rw [← he]
  exact hF.1 _

lemma Distance.mono (hρ : Distance k A ρ) (h : A ≤ B) : Distance k B ρ := by
  obtain ⟨d,hd,G,hk,hG,g,hg,R,h₁,h₂,he⟩ := hρ
  exact ⟨d,hd.trans h,G,hk,hG.mono (two_pow_real h),g,hg,R,h₁,h₂.trans (two_pow_real h),he⟩

lemma Distance.restrict (hρ : Distance k A ρ) (φ : X p u →+ X p s) (b : X p s) :
    Distance k A (fun x y => ρ (b + φ x) (b + φ y)) := by
  obtain ⟨d,hd,G,hk,hG,g,hg,R,h₁,h₂,he⟩ := hρ
  exact ⟨d,hd,G,hk,hG,_,hg.comp_add φ b,R,h₁,h₂,fun x y => he _ _⟩

#print axioms Test.mono
#print axioms Test.conj
#print axioms Test.restrict
#print axioms Distance.restrict
end Cyclic.Orders.Fibre
end
