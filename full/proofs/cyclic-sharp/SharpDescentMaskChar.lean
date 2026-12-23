import SharpDescentMaskBool
import SharpShortCharacters

/-! Exact Haar integration of individual frequency tuples. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory UnitAddTorus Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false

variable {d k : ℕ}

lemma mask_continuous (w : Vtx) : Continuous (fun h : Mask k d => mask h w) := by
  apply continuous_finsetSum
  intro i _
  by_cases h : i.val ⊆ w
  · simp only [if_pos h]; exact continuous_apply i
  · simp only [if_neg h]; exact continuous_const

lemma twist_char (q : Vtx → Z d) (w : Vtx) (x : Torus d) :
    Gowers.twist w.card (mFourier (q w) x) = mFourier (signed q w) x := by
  by_cases h : w.card % 2 = 0 <;> simp [signed,Gowers.twist,h,mFourier_neg]

lemma freq_sum {I : Type} [Fintype I] (f : I → Z d) (x : Torus d) :
    mFourier (∑ i, f i) x = ∏ i, mFourier (f i) x := by
  classical
  suffices ∀ s : Finset I, mFourier (∑ i ∈ s, f i) x = ∏ i ∈ s, mFourier (f i) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,mFourier_add,ih]

lemma mask_char (q : Vtx → Z d) (h : Mask k d) (w : Vtx) :
    Gowers.twist w.card (mFourier (q w) (mask h w)) =
      ∏ s : Coeff k, mFourier (if s.val ⊆ w then signed q w else 0) (h s) := by
  rw [twist_char]
  suffices ∀ S : Finset (Coeff k),
      mFourier (signed q w) (∑ s ∈ S, if s.val ⊆ w then h s else 0) =
        ∏ s ∈ S, mFourier (if s.val ⊆ w then signed q w else 0) (h s) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [torus_char_zero]
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,torus_char_add,ih]
    split <;> simp [mFourier_zero,torus_char_zero]

lemma mask_product (q : Vtx → Z d) (h : Mask k d) :
    weight (fun w => mFourier (q w) (mask h w)) =
      ∏ s : Coeff k, mFourier (testLabel q s.val) (h s) := by
  simp only [weight,mask_char,testLabel,freq_sum]
  exact prod_comm

theorem mono_integral (k : ℕ) (q : Vtx → Z d) :
    monoIntegral k q = if Survives k q then 1 else 0 := by
  simp only [monoIntegral,maskIntegral,mask_product,maskMeasure]
  rw [integral_fintype_prod_eq_prod (fun s : Coeff k => fun x => mFourier (testLabel q s.val) x)]
  by_cases h : Survives k q
  · rw [if_pos h]
    apply prod_eq_one
    intro s _
    rw [torus_integral_char,if_pos (h s.val s.property)]
  · rw [if_neg h]
    unfold Survives at h
    push Not at h
    obtain ⟨s,hs,hne⟩ := h
    exact prod_eq_zero (mem_univ (⟨s,hs⟩ : Coeff k))
      (by rw [torus_integral_char]; exact if_neg hne)

theorem mono_three (q : Vtx → Z d) :
    monoIntegral 3 q = if ∀ w, q w = q univ then 1 else 0 := by
  rw [mono_integral]
  simp only [survives_three]

theorem mono_two (q : Vtx → Z d) :
    monoIntegral 2 q = if Gowers.Affine q then 1 else 0 := by
  rw [mono_integral]
  simp only [survives_two]

#print axioms mono_integral
#print axioms mono_three
#print axioms mono_two

end Cyclic.Sharp.Vertical
