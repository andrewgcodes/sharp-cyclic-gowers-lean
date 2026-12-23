import SharpCoordHaarDefs

/-! A four-cube on a degree-three coordinate model is determined by
its fifteen nonbase vertices. For two lifts, the coordinate functions
of their group difference have degree at most three. Reflection and
integral Möbius inversion recover integrality at the missing vertex. -/
noncomputable section
namespace Cyclic.Sharp.Corner
open Coord Coord.Sampling Coord.Resolution Finset
set_option autoImplicit false

variable {d q k : ℕ}

theorem reflect {f : Vertex q → ℝ} (hf : BoolPoly k f) :
    BoolPoly k (fun s => f sᶜ) := by
  induction hf with
  | term u hu r =>
    simpa only [mono,subset_compl_iff_disjoint_right,mul_ite,mul_one,mul_zero,
      empty_subset,true_and,card_empty,zero_add] using
      (BoolPoly.face_poly ∅ u r).weak (by simpa using hu : (∅ : Vertex q).card + u.card ≤ k)
  | add _ _ ih ig => exact ih.add ig

lemma coeff_vanish {f : Vertex q → ℝ} (hf : BoolPoly k f)
    (s : Vertex q) (hs : k < s.card) : coeff s f = 0 := by
  induction hf with
  | term u hu r =>
    have hne : s ≠ u := by rintro rfl; omega
    rw [coeff_mono,if_neg hne]
  | @add f g _ _ ih ig =>
    change coeff s (f+g) = 0
    rw [map_add,ih,ig,add_zero]

lemma coeff_integral_below (f : Vertex q → ℝ) (s : Vertex q)
    (hf : ∀ u ⊆ s, IsZ (f u)) : IsZ (coeff s f) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [coeff_eq]
    apply (hf s (Subset.refl _)).sub
    apply IsZ.sum
    intro t
    have ht := proper_lt t.property
    exact ih _ ht fun u hu => hf u (hu.trans (Finset.ssubset_iff_subset_ne.mp ht).1)

theorem integral_base {f : Vertex 4 → ℝ} (hf : BoolPoly k f) (hk : k ≤ 3)
    (h : ∀ t : Vertex 4, t ≠ ∅ → IsZ (f t)) : IsZ (f ∅) := by
  have he := coeff_vanish (reflect hf) univ (by simpa using Nat.lt_succ_of_le hk)
  rw [coeff_eq,compl_univ,sub_eq_zero] at he
  rw [he]
  apply IsZ.sum
  intro t
  apply coeff_integral_below
  intro u hu
  apply h
  intro hz
  have hu' := (Finset.compl_eq_empty_iff _).mp hz
  rw [hu'] at hu
  exact (Finset.mem_erase.mp t.property).1 (Finset.Subset.antisymm (Finset.subset_univ _) hu)

theorem unique (G : Model d) {x y : G.fourCubes}
    (he : ∀ t, t ≠ ∅ → x.val t = y.val t) : x = y := by
  obtain ⟨f,hf,hx⟩ := x.property
  obtain ⟨g,hg,hy⟩ := y.property
  apply Subtype.ext
  funext t
  by_cases ht : t = ∅
  · subst t
    rw [← hx,← hy,G.project_eq]
    intro i
    apply integral_base ((hf.inv.mul hg).boolPoly i) (G.degree i)
    intro v hv
    exact (G.project_eq.mp ((hx v).trans ((he v hv).trans (hy v).symm))) i
  · exact he t ht

#print axioms integral_base
#print axioms unique
end Cyclic.Sharp.Corner
end
