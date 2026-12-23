import SharpBalanceDefs

/-! Polarization of the first three powers of integral affine forms
on the Boolean cube. Every allowed monomial lies in their real span. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Coord.Sampling Vertical MeasureTheory Finset
open scoped Classical
set_option autoImplicit false
variable {d k p : ℕ} {G : Model d}

namespace Lines

abbrev Param (R : Type) := R × (Fin 4 → R)
abbrev Word := Vertex 4

def atWord {R : Type} [AddCommGroup R] (v : Param R) (w : Word) := affine v.1 v.2 w

def real (v : Param ℤ) : Word → ℝ := fun w => ((atWord v w : ℤ) : ℝ)

lemma atWord_add {R : Type} [AddCommGroup R] (a b : Param R) (w : Word) :
    atWord (a+b) w = atWord a w + atWord b w := by
  simp only [atWord,affine,Prod.fst_add,Prod.snd_add,Pi.add_apply,sum_add_distrib]
  abel

lemma real_add (a b : Param ℤ) (w : Word) : real (a+b) w = real a w + real b w := by
  rw [real,atWord_add,Int.cast_add]
  rfl

lemma split_word {a b : ℕ} (w : Word) (hw : w.card ≤ a+b) :
    ∃ s : Terms 4 a, ∃ t : Terms 4 b, w = s.val ∪ t.val := by
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq (min_le_right a w.card)
  have ht : (w \ s).card ≤ b := by rw [card_sdiff_of_subset hs,hc]; omega
  exact ⟨⟨s,hc.trans_le (min_le_left _ _)⟩,⟨_,ht⟩,(union_sdiff_of_subset hs).symm⟩

lemma mono_product (s t : Word) : Coord.mono (s ∪ t) = Coord.mono s * Coord.mono t := by
  funext w
  by_cases hs : s ⊆ w <;> by_cases ht : t ⊆ w <;> simp [Coord.mono,union_subset_iff,hs,ht]

lemma mono_first (s : Word) (hs : s.card ≤ 1) : ∃ v : Param ℤ, Coord.mono s = real v := by
  by_cases h : s = ∅
  · subst s
    refine ⟨(1,0),?_⟩
    funext w
    simp [Coord.mono,real,atWord,affine]
  obtain ⟨j,rfl⟩ := card_eq_one.mp (le_antisymm hs (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))
  refine ⟨(0,Pi.single j 1),?_⟩
  funext w
  by_cases hj : j ∈ w <;> simp [Coord.mono,real,atWord,affine,Pi.single_apply,hj]

lemma mono_second (s : Word) (hs : s.card ≤ 2) :
    ∃ a b : Param ℤ, Coord.mono s = real a * real b := by
  obtain ⟨t,u,ht⟩ := split_word (a := 1) (b := 1) s hs
  obtain ⟨a,ha⟩ := mono_first _ t.property
  obtain ⟨b,hb⟩ := mono_first _ u.property
  exact ⟨a,b,by rw [ht,mono_product,ha,hb]⟩

lemma mono_third (s : Word) (hs : s.card ≤ 3) :
    ∃ a b c : Param ℤ, Coord.mono s = real a * real b * real c := by
  obtain ⟨t,u,ht⟩ := split_word (a := 2) (b := 1) s hs
  obtain ⟨a,b,ha⟩ := mono_second _ t.property
  obtain ⟨c,hc⟩ := mono_first _ u.property
  exact ⟨a,b,c,by rw [ht,mono_product,ha,hc]⟩

lemma detects (F : (Word → ℝ) →ₗ[ℝ] ℝ) (hk : 1 ≤ k) (hk' : k ≤ 3)
    (h : ∀ v : Param ℤ, F (real v ^ k) = 0) (s : Word) (hs : s.card ≤ k) :
    F (Coord.mono s) = 0 := by
  interval_cases k
  · obtain ⟨a,ha⟩ := mono_first s hs
    simpa only [ha,pow_one] using h a
  · obtain ⟨a,b,hab⟩ := mono_second s hs
    have he : (2:ℝ) • Coord.mono s = real (a+b)^2 - real a^2 - real b^2 := by
      funext w
      simp only [hab,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Pi.sub_apply,Pi.pow_apply,real_add]
      ring
    have ht := congrArg F he
    rw [map_smul,map_sub,map_sub,h,h,h,smul_eq_mul] at ht
    linarith
  · obtain ⟨a,b,c,hab⟩ := mono_third s hs
    have he : (6:ℝ) • Coord.mono s = real (a+b+c)^3 - real (a+b)^3 - real (a+c)^3 -
        real (b+c)^3 + real a^3 + real b^3 + real c^3 := by
      funext w
      simp only [hab,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,
        Pi.pow_apply,real_add]
      ring
    have ht := congrArg F he
    simp only [map_smul,map_sub,map_add,h,smul_eq_mul] at ht
    linarith

#print axioms detects
end Lines
end Cyclic.Sharp.Balance
end
