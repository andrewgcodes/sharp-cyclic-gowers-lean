import OrdersShortNearFourMax

noncomputable section
namespace Cyclic.Orders.NearFour
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Width
open Matrix
open scoped Matrix


variable {r : ℕ} {A B : Mat r}

lemma representative (ha : A.det ≠ 0) (t : Residue A) :
    ∃ x : Z r, Submodule.Quotient.mk x = t ∧ ∀ i, 0 ≤ A.cramer x i ∧ A.cramer x i < |A.det| := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range A.mulVecLin) t
  let z : Z r := fun i => A.cramer x i / A.det
  refine ⟨x-A *ᵥ z,?_,?_⟩
  · apply (Submodule.Quotient.eq _).mpr
    refine ⟨-z,?_⟩
    rw [map_neg,mulVecLin_apply];abel
  intro i
  rw [map_sub,cramer_mul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change 0 ≤ A.cramer x i - A.det * (A.cramer x i / A.det) ∧ _
  simp only [z,← Int.emod_def]
  exact ⟨Int.emod_nonneg _ ha,Int.emod_lt_abs _ ha⟩

lemma bucket {D : ℤ} (hd : 0 < D) (r : ℕ) :
    ∃ f : ℤ → Fin (r+1), ∀ x y, 0 ≤ x → x < D → 0 ≤ y → y < D →
      f x = f y → ((r:ℤ)+1) * |x-y| ≤ D := by
  let n := (r:ℤ)+1
  have hn : 0 < n := by unfold n;omega
  have hl (x : ℤ) (h : 0 ≤ x ∧ x < D) : (n*x/D).toNat < r+1 := by
    have hu := Int.ediv_lt_of_lt_mul hd (mul_lt_mul_of_pos_left h.2 hn)
    unfold n at *
    omega
  let f : ℤ → Fin (r+1) := fun x => if h : 0 ≤ x ∧ x < D then
    ⟨_,hl x h⟩ else 0
  refine ⟨f,?_⟩
  intro x y hx hx' hy hy' he
  have ht := congrArg Fin.val he
  simp only [f,dif_pos (And.intro hx hx'),dif_pos (And.intro hy hy')] at ht
  have hq : n*x/D = n*y/D := by
    have := Int.ediv_nonneg (mul_nonneg hn.le hx) hd.le
    have := Int.ediv_nonneg (mul_nonneg hn.le hy) hd.le
    omega
  have h₁ := Int.mul_ediv_add_emod (n*x) D
  rw [hq] at h₁
  have h₂ := Int.mul_ediv_add_emod (n*y) D
  have h₃ := Int.emod_nonneg (n*x) hd.ne'
  have h₄ := Int.emod_nonneg (n*y) hd.ne'
  have h₅ := Int.emod_lt_of_pos (n*x) hd
  have h₆ := Int.emod_lt_of_pos (n*y) hd
  change n*|x-y| ≤ D
  rw [← abs_of_pos hn,← abs_mul,abs_le]
  constructor <;> linarith

lemma sum_cost {z : Z r} {D : ℤ} (hd : 0 < D)
    (h : ∀ i, ((r:ℤ)+1)*|z i| ≤ D) : ∑ i, |z i| ≤ D := by
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℤ)+1 by positivity)
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

def points {ι : Type} (P : Z r →ₗ[ℤ] (ι → ℤ)) (R : ℝ) :=
  {x : Z r | ∀ i, |(P x i:ℝ)| ≤ R}

lemma combine (A : Mat r) (z : Z r) : A *ᵥ z = ∑ i, z i • A.col i := by
  funext j
  simp [mulVec,dotProduct,Finset.sum_apply,Matrix.col,mul_comm]

lemma in_points {ι : Type} {P : Z r →ₗ[ℤ] (ι → ℤ)} {R : ℝ}
    (hR : 0 < R) (ha : A.det ≠ 0) (h : ∀ i, A.col i ∈ points P R) {x : Z r}
    (hx : ∀ i, ((r:ℤ)+1)*|A.cramer x i| ≤ |A.det|) : x ∈ points P R := by
  have hs := sum_cost (abs_pos.mpr ha) hx
  intro j
  have he : (A.det:ℝ)*(P x j:ℝ) = ∑ i, (A.cramer x i:ℝ) * (P (A.col i) j:ℝ) := by
    have he := congrArg (fun v => P v j) ((A.mulVec_cramer x).symm.trans (combine _ _))
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    exact_mod_cast he
  have hs' : ∑ i, |(A.cramer x i:ℝ)| ≤ |(A.det:ℝ)| := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (by exact_mod_cast ha : (A.det:ℝ) ≠ 0))
  rw [← abs_mul,he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hs' hR.le)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

theorem determinant_bound {ι : Type} {P : Z r →ₗ[ℤ] (ι → ℤ)} {R : ℝ}
    (hR : 0 < R) (ha : A.det ≠ 0) (h : ∀ i, A.col i ∈ points P R)
    (hf : (points P R).Finite) :
    A.det.natAbs ≤ (r+1)^r * (points P R).ncard := by
  choose x hx hb using representative ha
  obtain ⟨f,he⟩ := bucket (abs_pos.mpr ha) r
  let colour (t : Residue A) (i : Fin r) := f (A.cramer (x t) i)
  let _ := finite_residue ha
  let _ := Fintype.ofFinite (Residue A)
  let _ := hf.fintype
  have hs (c : Fin r → Fin (r+1)) :
      Fintype.card {t // colour t = c} * 1 ≤ Fintype.card (points P R) := by
    rw [mul_one]
    let X := {t // colour t = c}
    cases isEmpty_or_nonempty X with
    | inl h => change Fintype.card X ≤ _;simp
    | inr hX =>
      let o := Classical.arbitrary X
      have hm (t : X) : x t.val - x o.val ∈ points P R := by
        apply in_points hR ha h
        intro i
        rw [map_sub,Pi.sub_apply]
        exact he _ _ (hb _ _).1 (hb _ _).2 (hb _ _).1 (hb _ _).2
          (congrFun (t.property.trans o.property.symm) i)
      apply Fintype.card_le_of_injective (fun t : X => (⟨_,hm t⟩ : points P R))
      intro u v huv
      have h₁ : x u.val = x v.val := sub_left_inj.mp (congrArg Subtype.val huv)
      exact Subtype.ext ((hx _).symm.trans ((congrArg Submodule.Quotient.mk h₁).trans (hx _)))
  have hc := count colour hs
  rw [mul_one,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← Nat.card_eq_fintype_card (α := Residue A),card_range ha] at hc
  rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hc

#print axioms determinant_bound
end Width
end Cyclic.Orders.NearFour
end
