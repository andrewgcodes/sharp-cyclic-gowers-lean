import CoordResolutionLocal

/-! Coefficients of Boolean polynomials. Recursive Möbius inversion is a
linear operator over ℝ and uses only integer sums and differences. -/

noncomputable section
namespace Cyclic.Coord.Sampling
open Finset Resolution
set_option autoImplicit false
variable {q d k a : ℕ}

abbrev proper (s : Vertex q) := s.powerset.erase s

lemma proper_lt {s t : Vertex q} (h : t ∈ proper s) : t ⊂ s :=
  Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp h).2,(mem_erase.mp h).1⟩

def coeff (s : Vertex q) : (Vertex q → ℝ) →ₗ[ℝ] ℝ :=
  Finset.strongInductionOn (p := fun _ => (Vertex q → ℝ) →ₗ[ℝ] ℝ) s
    (fun u ih => LinearMap.proj u - ∑ t : proper u, ih t.val (proper_lt t.property))

lemma coeff_eq (s : Vertex q) (f : Vertex q → ℝ) :
    coeff s f = f s - ∑ t : proper s, coeff t.val f := by
  unfold coeff
  rw [Finset.strongInductionOn_eq, LinearMap.sub_apply, LinearMap.sum_apply]
  rfl

lemma coeff_mono (s u : Vertex q) (r : ℝ) :
    coeff s (fun x => r * mono u x) = if s = u then r else 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [coeff_eq]
    have he (t : proper s) :
        coeff t.val (fun x => r * mono u x) = if t.val = u then r else 0 :=
      ih _ (proper_lt t.property)
    simp_rw [he]
    rw [← Finset.sum_subtype (proper s) (fun _ => Iff.rfl)
      (fun t => if t = u then r else 0), Finset.sum_ite_eq']
    by_cases hu : s = u
    · subst u; simp [mono,proper]
    · simp [mono,proper,mem_powerset,hu,Ne.symm hu]

lemma coeff_integral (s : Vertex q) {f : Vertex q → ℝ} (h : ∀ t, IsZ (f t)) :
    IsZ (coeff s f) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [coeff_eq]
    exact (h s).sub (IsZ.sum fun t => ih _ (proper_lt t.property))

lemma coeff_poly (s : Vertex q) {f : Vertex a → Vertex q → ℝ}
    (h : ∀ t, BoolPoly k (fun x => f x t)) : BoolPoly k (fun x => coeff s (f x)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    simp_rw [coeff_eq s]
    exact (h s).sub ((BoolPoly.grading a).sum (f := fun t : proper s => fun x => coeff t.val (f x))
      (fun t _ => ih _ (proper_lt t.property)))

lemma coeff_cross {w : Fin d → ℕ} (s : Vertex q) {f : Vec d → Vec d → Vertex q → ℝ}
    (h : ∀ t, Cross w k (fun x y => f x y t)) : Cross w k (fun x y => coeff s (f x y)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    simp_rw [coeff_eq s]
    exact (h s).sub (Cross.sum (p := fun t : proper s => fun x y => coeff t.val (f x y))
      (fun t => ih _ (proper_lt t.property)))

abbrev Terms (q k : ℕ) := {s : Vertex q // s.card ≤ k}

lemma expansion {f : Vertex q → ℝ} (h : BoolPoly k f) (t : Vertex q) :
    ∑ s : Terms q k, coeff s.val f * mono s.val t = f t := by
  induction h with
  | term u hu r =>
    let v : Terms q k := ⟨u,hu⟩
    rw [sum_eq_single v]
    · simp [v,coeff_mono]
    · intro s _ hne
      rw [coeff_mono,if_neg (show s.val ≠ u from fun he => hne (Subtype.ext he)),zero_mul]
    · simp
  | @add f g _ _ ih ig =>
    change ∑ s : Terms q k, coeff s.val (f+g) * mono s.val t = _
    simp only [map_add,add_mul,sum_add_distrib,ih,ig]

lemma terms_card (q k : ℕ) (hk : k ≤ 3) : Fintype.card (Terms q k) ≤ 4 * (q+1)^3 := by
  let p := fun i => powersetCard i (univ : Finset (Fin q))
  have he : (univ.filter (fun s : Vertex q => s.card ≤ k)) ⊆ (range 4).biUnion p := by
    intro s hs
    refine mem_biUnion.mpr ⟨s.card,mem_range.mpr (Nat.lt_succ_of_le ((mem_filter.mp hs).2.trans hk)),?_⟩
    exact mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  rw [Fintype.card_subtype]
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ range 4, (q+1)^3 := by
      apply sum_le_sum
      intro i hi
      dsimp only [p]
      rw [card_powersetCard,card_univ,Fintype.card_fin]
      exact (Nat.choose_le_pow q i).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hi; omega)))
    _ = _ := by simp

#print axioms coeff_mono
#print axioms expansion
#print axioms terms_card
end Cyclic.Coord.Sampling
end
