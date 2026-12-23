import OrdersPromoteNearFourDefs
import OrdersMomentsNearFourDefs

/-! Deleting unused candidates preserves the full update, including
the local normalization at each remaining candidate. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical
set_option autoImplicit false
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S] {m : ℕ} {R η : ℝ}

lemma taper_vanish (m : ℕ) {y : ℝ} (hR : 1 ≤ R) (hy : 2*R ≤ y) :
    taper m R y = 0 := by
  apply max_eq_right
  apply sub_nonpos.mpr
  apply Real.exp_le_exp.mpr
  have hr : 0 < R := by linarith
  have hd : 1 ≤ max (y-R) 0 / R :=
    (le_div_iff₀ hr).mpr ((show 1*R ≤ y-R by linarith).trans (le_max_left _ _))
  have hn : -(20:ℝ) * (m+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  exact (mul_le_mul_of_nonpos_left hd hn).trans_eq (mul_one _)

lemma restrict_update (m : ℕ) (η : ℝ) (hR : 1 ≤ R) (y : I → ℝ)
    (g : S → ℝ) (φ : I → S → ℂ) (out : I → ℂ)
    (e : J → I) (he : Function.Injective e) (hz : ∀ i ∉ Set.range e, 2*R ≤ y i) :
    update m η R (y ∘ e) g (φ ∘ e) (out ∘ e) = update m η R y g φ out := by
  have ht (i) (hi : i ∉ Set.range e) := taper_vanish m hR (hz i hi)
  have hw (i) (hi : i ∉ Set.range e) : weights m η R y g φ i = 0 := by
    simp only [weights,weight,ht i hi,zero_mul,zero_div]
  have hW (j : J) :
      weights m η R (y ∘ e) g (φ ∘ e) j = weights m η R y g φ (e j) := by
    simp only [weights,weight,H,Function.comp_apply]
    congr 2
    exact Fintype.sum_of_injective e he _ _
      (fun i hi => by rw [ht i hi,zero_mul]) (fun _ => rfl)
  have hsum := Fintype.sum_of_injective e he _ _ hw hW
  have hnum : (∑ j, weights m η R (y ∘ e) g (φ ∘ e) j * (out (e j)).re) =
       ∑ i, weights m η R y g φ i * (out i).re :=
    Fintype.sum_of_injective e he _ _ (fun i hi => by rw [hw i hi,zero_mul])
      (fun j => by rw [hW])
  simp only [update,combine,Function.comp_apply,hnum,hsum]

lemma Matching.reduce {δ : ℝ} {y : I → ℝ} {y' : J → ℝ}
    {φ : I → S → ℂ} {φ' : J → S → ℂ} {out : I → ℂ} {out' : J → ℂ}
    (h : Matching R δ y y' φ φ' out out') (hR : 1 ≤ R) (m : ℕ) (η : ℝ)
    (g g' : S → ℝ) :
    ∃ (s : Finset I) (e : s → J),
      update m η R y g φ out = update m η R (y ∘ Subtype.val) g (φ ∘ Subtype.val)
        (out ∘ (Subtype.val : s → I)) ∧
      update m η R y' g' φ' out' = update m η R (y' ∘ e) g' (φ' ∘ e) (out' ∘ e) ∧
      ∀ i : s, |y i - y' (e i)| ≤ δ ∧
        (∀ l, ‖φ i l - φ' (e i) l‖ ≤ δ) ∧ ‖out i - out' (e i)‖ ≤ δ := by
  obtain ⟨s,t,e,hs,ht,hm⟩ := h
  refine ⟨s,fun i => (e i).val,?_,?_,hm⟩
  · exact (restrict_update m η hR y g φ out (Subtype.val : s → I) Subtype.val_injective
      (fun i hi => hs i (fun h => hi ⟨⟨i,h⟩,rfl⟩))).symm
  symm
  apply restrict_update m η hR _ _ _ _ _ (Subtype.val_injective.comp e.injective)
  intro i hi
  exact ht i fun h => hi ⟨e.symm ⟨i,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

#print axioms Matching.reduce
end Cyclic.Orders.NearFour.Selector
end
