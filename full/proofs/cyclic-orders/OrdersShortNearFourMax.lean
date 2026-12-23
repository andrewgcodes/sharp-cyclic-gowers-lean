import OrdersShortNearFourIndex

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Width
open Matrix
open scoped Matrix


variable {r : ℕ} {A B : Mat r}

theorem det_vanish {S : Set (Z r)} (hs : Submodule.span ℤ S = ⊤)
    (h : ∀ M : Mat r, (∀ i, M.col i ∈ S) → M.det = 0)
    (T : Finset (Fin r)) (M : Mat r) (hm : ∀ i ∉ T, M.col i ∈ S) : M.det = 0 := by
  induction T using Finset.induction_on generalizing M with
  | empty => exact h M fun i => hm i (by simp)
  | @insert j T _ ih =>
    have he : ∀ z ∈ S, M.cramer z j = 0 := by
      intro z hz
      rw [cramer_apply]
      apply ih
      intro i hi
      by_cases he : i = j
      · subst i;rw [column_self];exact hz
      rw [column_other _ _ he]
      exact hm i (by simp [he,hi])
    have h' : Submodule.span ℤ S ≤ LinearMap.ker ((LinearMap.proj j).comp M.cramer) :=
      Submodule.span_le.mpr he
    rw [hs] at h'
    have h₀ : M.cramer (M.col j) j = 0 := h' Submodule.mem_top
    rw [cramer_apply,show M.updateCol j (M.col j) = M from by
      ext i l;by_cases hl : l=j
      · subst l;rw [updateCol_self];rfl
      · rw [updateCol_ne hl]] at h₀
    exact h₀

lemma largest {S : Set (Z r)} (hf : S.Finite) (hs : Submodule.span ℤ S = ⊤)
    (hz : 0 ∈ S) :
    ∃ A : Mat r, A.det ≠ 0 ∧ (∀ i, A.col i ∈ S) ∧
      ∀ z ∈ S, ∀ i, |A.cramer z i| ≤ |A.det| := by
  let _ := hf.fintype
  let _ : Nonempty S := ⟨⟨0,hz⟩⟩
  let m (f : Fin r → S) : Mat r := Matrix.of (fun i j => (f j).val i)
  obtain ⟨f,_,hmax⟩ := univ.exists_max_image (fun f => |(m f).det|) univ_nonempty
  have he (M : Mat r) (h : ∀ i, M.col i ∈ S) : |M.det| ≤ |(m f).det| :=
    hmax (fun i => ⟨M.col i,h i⟩) (mem_univ _)
  refine ⟨m f,?_,fun i => (f i).property,?_⟩
  · intro hdet
    have h (M : Mat r) (hm : ∀ i, M.col i ∈ S) : M.det = 0 := by
      have hh := he M hm
      simpa [hdet] using hh
    have hh := det_vanish hs h univ 1 (by simp)
    simp at hh
  · intro z h i
    rw [cramer_apply]
    apply he
    intro j
    by_cases hj : j=i
    · subst j;rw [column_self];exact h
    rw [column_other _ _ hj];exact (f j).property

lemma dot_estimate (x y : Z r) (N M : ℤ) (hN : 0 ≤ N)
    (hx : ∀ i, |x i| ≤ N) (hy : ∀ i, |y i| ≤ M) : |x ⬝ᵥ y| ≤ r * (N * M) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h (i : Fin r) : |x i * y i| ≤ N*M := by
    rw [abs_mul]
    exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hN
  simpa using (sum_le_sum (s := univ) (fun i _ => h i))

lemma dual_eval (hA : A.det ≠ 0) {x : Z r} (hx : ∀ i, |A.cramer x i| ≤ |A.det|) (z : Z r) :
    (z ⬝ᵥ x).natAbs ≤ r * weight Aᵀ z := by
  have h (i : Fin r) : |(z ᵥ* A) i| ≤ (weight Aᵀ z:ℤ) := by
    rw [← mulVec_transpose,← Int.natCast_natAbs]
    exact_mod_cast (le_height (Aᵀ *ᵥ z) i).trans (le_max_right _ _)
  have h' := dot_estimate _ _ _ _ (Int.natCast_nonneg _) h hx
  rw [← dotProduct_mulVec,mulVec_cramer,dotProduct_smul,smul_eq_mul,abs_mul,
    ← mul_assoc,mul_comm |A.det|] at h'
  have ht := le_of_mul_le_mul_right h' (abs_pos.mpr hA)
  rw [← Int.natCast_natAbs] at ht
  exact_mod_cast ht

end Width
end Cyclic.Orders.NearFour
end
