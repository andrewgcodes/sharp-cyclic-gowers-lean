import OrdersMomentsAgreementDefs
import OrdersMomentsRecover
import OrdersModelCube

/-! A function with integral differences of order e+1 has degree-e
Boolean lifts on cubes of all dimensions. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Moments
variable {H : Type} [AddCommGroup H] {e k d : ℕ}

lemma cube_inversion (f : H → ℝ) (c : Params k H) (s : Word k) :
    signed s (fun u => diff u f c) = f (slot s c) := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp [diff,signed]
  | @insert i s hi ih =>
    let y : Params k H := (c.1,c.2 + c.1 i)
    have he : signed s (fun u => diff (insert i u) f c) =
        signed s (fun u => diff u f c - diff u f y) :=
      signed_congr (fun u hu => diff_insert (fun h => hi (hu h)) f c)
    have hy : slot s y = slot (insert i s) c := by
      rw [slot_insert hi]
      simp only [y,slot_eq]
      abel
    rw [signed_insert hi,he,signed_sub,sub_sub_cancel,ih,hy]

lemma int_diff_eq {f : H → ℝ} (hf : ∀ c : Params d H, ∃ z : ℤ,
    alt (fun t => f (slot t c)) = (z:ℝ)) {s : Word k} (hs : s.card = d) (c : Params k H) :
    ∃ z : ℤ, diff s f c = (z:ℝ) := by
  let g : Fin d ↪ Fin k :=
    (equivFinOfCardEq hs).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  have he : (univ.map g) = s := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨l,_,rfl⟩ := mem_map.mp hj
      exact ((equivFinOfCardEq hs).symm l).2
    · simp [hs]
  obtain ⟨z,hz⟩ := hf (c.1 ∘ g,c.2)
  refine ⟨z,?_⟩
  rw [← hz,diff,← he,signed_map,← signed_full]
  apply signed_congr
  intro v _
  simp only [slot_eq,sum_map,Function.comp_apply]

lemma int_diff_high {f : H → ℝ} (hf : ∀ c : Params d H, ∃ z : ℤ,
    alt (fun t => f (slot t c)) = (z:ℝ)) {s : Word k} (hs : d ≤ s.card) (c : Params k H) :
    ∃ z : ℤ, diff s f c = (z:ℝ) := by
  induction s using Finset.induction_on generalizing c with
  | empty => exact int_diff_eq (s := ∅) hf (Nat.le_zero.mp hs).symm c
  | @insert i s hi ih =>
    by_cases hh : d ≤ s.card
    · obtain ⟨z,hz⟩ := ih hh c
      obtain ⟨y,hy⟩ := ih hh (c.1,c.2+c.1 i)
      exact ⟨z-y,by rw [diff_insert hi,hz,hy,Int.cast_sub]⟩
    · rw [card_insert_of_notMem hi] at hs
      exact int_diff_eq hf (by rw [card_insert_of_notMem hi]; omega) c

theorem lift_boolean {f : H → ℝ} (hf : ∀ c : Params (e+1) H, ∃ z : ℤ,
    alt (fun t => f (slot t c)) = (z:ℝ)) (c : Params k H) :
    ∃ g : Word k → ℝ, BoolPoly e g ∧ ∀ t, ∃ z : ℤ, f (slot t c) - g t = z := by
  let a := fun u : Word k => ((-1:ℤ)^u.card) • diff u f c
  let g := fun t : Word k => ∑ u : Word k with u.card ≤ e, a u * mono u t
  have hg : BoolPoly e g :=
    (Cyclic.Coord.BoolPoly.grading k).sum
      (f := fun u t => a u * mono u t)
      (fun u hu => Cyclic.Coord.BoolPoly.term u (mem_filter.mp hu).2 _)
  refine ⟨g,hg,?_⟩
  intro t
  have he : g t = ∑ u ∈ t.powerset with u.card ≤ e, a u := by
    have hu : t.powerset = univ.filter (fun u => u ⊆ t) := by ext; simp
    rw [hu]
    simp only [g,mono,sum_filter,mul_ite,mul_one,mul_zero]
    apply sum_congr rfl
    intro u _
    split_ifs <;> rfl
  let U := t.powerset.filter fun u => ¬u.card ≤ e
  have hu (u : Word k) (h : u ∈ U) : ∃ z : ℤ, a u = z := by
    obtain ⟨z,hz⟩ := int_diff_high hf (Nat.lt_of_not_ge (mem_filter.mp h).2) c
    exact ⟨((-1:ℤ)^u.card) * z,by simp [a,hz,zsmul_eq_mul]⟩
  have hp (u : Word k) : ∃ z : ℤ, u ∈ U → a u = z := by
    by_cases h : u ∈ U
    · obtain ⟨z,hz⟩ := hu u h
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun he => (h he).elim⟩
  choose z hz using hp
  refine ⟨∑ u ∈ U, z u,?_⟩
  rw [he,← cube_inversion f c t,Int.cast_sum]
  change (∑ u ∈ t.powerset, a u) - _ = _
  rw [← sum_filter_add_sum_filter_not t.powerset (fun u => u.card ≤ e) a,add_sub_cancel_left]
  exact sum_congr rfl hz

theorem weighted_polynomial (G : Model d) (hw : ∀ i, G.w i = e)
    (hm : ∀ x y, G.mul x y = x+y) (f : H → Vec d)
    (hf : ∀ j, ∀ c : Params (e+1) H, ∃ z : ℤ, alt (fun t => f (slot t c) j) = (z:ℝ)) :
    G.Polynomial f := by
  intro k x h
  choose g hg hz using fun j => lift_boolean (f := fun y => f y j) (hf j) (h,x)
  refine ⟨fun t j => g j t,(G.cube_iff _).mpr (fun j => ?_),?_⟩
  · rw [hw]
    exact hg j
  intro t
  apply Model.equiv_iff.mpr
  refine ⟨fun j => f (slot t (h,x)) j - g j t,fun j => hz j t,?_⟩
  rw [hm]
  ext j
  exact add_sub_cancel _ _

#print axioms weighted_polynomial
end Cyclic.Orders.Agreement
end
