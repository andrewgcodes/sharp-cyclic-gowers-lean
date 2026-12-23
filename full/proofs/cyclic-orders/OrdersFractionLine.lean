import OrdersFractionMinor

/-! An affine rank bound on an integer label
tuple gives a cardinality bound using only the dimension
of the line, even when the tuple is much longer. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}


open Joint.Capacity (offsets offsets_card in_offsets)
variable [NeZero p]

theorem line_count {D : ZMod p → Prop} {w : ZMod p → Fin d → ℤ}
    (h : LineRank r D (fun x => cast d (w x)))
    (hw : ∀ x, D x → ∀ j, (w x j).natAbs ≤ 2^n) :
    ∃ S : Finset (Fin d → ℤ), S.card ≤ 2^((n+2)*r) ∧ ∀ x, D x → w x ∈ S := by
  obtain ⟨l,hl,F,c,hF⟩ := h
  obtain ⟨k,hk,a,ha⟩ := affine_minor F c
  let H := (univ.filter D).image w
  refine ⟨H,?_,fun x hx => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩
  have hcard : H.card ≤ (offsets k n).card := by
    apply card_le_card_of_injOn (fun z => z ∘ a)
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      apply in_offsets
      intro i
      have ht := hw x (mem_filter.mp hx).2 (a i)
      exact_mod_cast (show |w x (a i)| ≤ (2:ℤ)^n by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast ht)
    intro z hz y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu⟩ := hF i (mem_filter.mp hi).2
    obtain ⟨v,hv⟩ := hF j (mem_filter.mp hj).2
    change cast d (w i) = c + F u at hu
    change cast d (w j) = c + F v at hv
    have hc : cast d (w i) = cast d (w j) := by
      rw [hu,hv]
      apply ha
      intro k
      rw [← hu,← hv]
      exact congrArg (Int.cast : ℤ → ℝ) (congrFun he k)
    exact funext fun k => Int.cast_injective (α:=ℝ) (congrFun hc k)
  exact (hcard.trans offsets_card).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (hk.trans hl)))

#print axioms line_count

end Cyclic.Orders.Joint.Fraction
end
