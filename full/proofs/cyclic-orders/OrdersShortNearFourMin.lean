import OrdersShortNearFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Width
open Matrix
open scoped Matrix
abbrev Z (r : ℕ) := Fin r → ℤ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
variable {r : ℕ} {A B : Mat r}

def height (x : Z r) : ℕ := univ.sup (fun i => (x i).natAbs)

lemma le_height (x : Z r) (i : Fin r) : (x i).natAbs ≤ height x :=
  Finset.le_sup (f := fun i => (x i).natAbs) (mem_univ i)

lemma height_lt {x : Z r} {n : ℕ} (hn : 0 < n) (h : ∀ i, (x i).natAbs < n) : height x < n :=
  (Finset.sup_lt_iff hn).mpr fun i _ => h i

lemma small {x : Z r} (h : height x < 1) : x = 0 := by
  ext i
  have hi := le_height x i
  change x i = 0
  omega

lemma card_range (hA : A.det ≠ 0) :
    Nat.card ((Z r) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  have h : Function.Injective A.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hA
  let e := LinearEquiv.ofInjective A.mulVecLin h
  rw [← Submodule.natAbs_det_equiv _ e,← LinearMap.det_toLin' A]
  rfl

lemma cramer_mul (A : Mat r) (x : Z r) : A.cramer (A *ᵥ x) = A.det • x := by
  rw [cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]

lemma cramer_inj (hA : A.det ≠ 0) : Function.Injective A.cramer := by
  intro x y h
  have h' := congrArg (A.mulVecLin) h
  simp only [mulVecLin_apply,mulVec_cramer] at h'
  ext i
  exact mul_left_cancel₀ hA (congrFun h' i)

lemma column_self (A : Mat r) (i : Fin r) (z : Z r) :
    (A.updateCol i z).col i = z := funext fun _ => updateCol_self

lemma column_other (A : Mat r) {i j : Fin r} (z : Z r) (h : j ≠ i) :
    (A.updateCol i z).col j = A.col j := funext fun _ => updateCol_ne h

def weight (A : Mat r) (z : Z r) := max 1 (height (A *ᵥ z))
def mass (A B : Mat r) := ∏ i, weight A (B.col i)

structure Greedy (A B : Mat r) : Prop where
  det : B.det ≠ 0
  best : ∀ M : Mat r, M.det ≠ 0 → mass A B ≤ mass A M

lemma greedy (A : Mat r) : ∃ B, Greedy A B := by
  have h : ∃ n, ∃ B : Mat r, B.det ≠ 0 ∧ mass A B = n := ⟨_,1,by simp,rfl⟩
  obtain ⟨B,hB,hb⟩ := Nat.find_spec h
  exact ⟨B,hB,fun M hM => hb.trans_le (Nat.find_min' h ⟨M,hM,rfl⟩)⟩

lemma Greedy.vanish (h : Greedy A B) {z : Z r} {i : Fin r}
    (hs : weight A z < weight A (B.col i)) : B.cramer z i = 0 := by
  rw [cramer_apply]
  by_contra hp
  have hm := h.best _ hp
  unfold mass at hm
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j =>
    weight A ((B.updateCol i z).col j)) (mem_univ i),column_self] at hm
  have he : ∏ j ∈ univ.erase i, weight A ((B.updateCol i z).col j) =
      ∏ j ∈ univ.erase i, weight A (B.col j) := by
    exact prod_congr rfl fun j hj => by rw [column_other B z (mem_erase.mp hj).1]
  rw [he] at hm
  exact (mul_lt_mul_of_pos_right hs (Finset.prod_pos fun _ _ =>
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))).not_ge hm

def active (A B : Mat r) (N : ℕ) := univ.filter fun i => weight A (B.col i) < N
def smallSpan (A : Mat r) (N : ℕ) := Submodule.span ℤ {z : Z r | height (A *ᵥ z) < N}

lemma Greedy.rank (h : Greedy A B) {N : ℕ} (hn : 1 < N) :
    finrank ℤ (smallSpan A N) ≤ (active A B N).card := by
  let l : smallSpan A N →ₗ[ℤ] (↥(active A B N) → ℤ) :=
    LinearMap.pi (fun i => (LinearMap.proj i.val).comp (B.cramer.comp (smallSpan A N).subtype))
  have kill (i) (hi : i ∉ active A B N) (x : smallSpan A N) : B.cramer x.val i = 0 := by
    have hsub : smallSpan A N ≤ LinearMap.ker ((LinearMap.proj i).comp B.cramer) := by
      apply Submodule.span_le.mpr
      intro z hz
      apply h.vanish
      exact (max_lt hn (show height (A *ᵥ z) < N from hz)).trans_le
        (le_of_not_gt fun hl => hi (mem_filter.mpr ⟨mem_univ _,hl⟩))
    exact hsub x.property
  have hl : Function.Injective l := by
    intro x y he
    apply Subtype.ext
    apply cramer_inj h.det
    funext i
    by_cases hi : i ∈ active A B N
    · exact congrFun he ⟨i,hi⟩
    rw [kill i hi x,kill i hi y]
  simpa using LinearMap.finrank_le_finrank_of_injective (f := l) hl

end Width
end Cyclic.Orders.NearFour
end
