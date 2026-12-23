import SharpControlCover

/-! Simultaneous reduction modulo the two lattices. Positive integer
multiples of each generator suffice. Arbitrary changes of rational basis
are allowed, and no quantitative bound on the index is needed. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Finset
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}

/-- A finite-cover condition in the ordered basis of the source. -/
def ScaledAxes (φ : Vec d → Vec e) : Prop :=
  ∀ i, ∃ m : ℕ, 0 < m ∧ integral (φ (axis i m))

namespace Filtered
variable (h : Filtered G J φ)
include h

lemma equiv_reflect (hd : ∀ x, integral (φ x) → integral x) {x y : Vec d}
    (he : J.EquivMod (φ x) (φ y)) : G.EquivMod x y := by
  apply hd
  rw [h.mul,h.inv]
  exact he

lemma axis_multiple {i : Fin d} {t : ℝ} (ht : integral (φ (axis i t))) (n : ℤ) :
    integral (φ (axis i (t*n))) := by
  have aux (m : ℕ) : integral (φ (axis i (t*m))) := by
    induction m with
    | zero =>
      have hz : axis i 0 = 0 := by ext j; simp [axis]
      rw [Nat.cast_zero,mul_zero,hz,h.zero]
      exact integral_zero
    | succ m ih =>
      rw [Nat.cast_succ,mul_add,mul_one,← G.mul_axis,h.mul]
      exact J.mul_integral ih ht
  cases n with
  | ofNat m => simpa using aux m
  | negSucc m =>
    have ha := J.inv_integral (aux (m+1))
    rw [← h.inv,G.inv_axis] at ha
    simpa only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one,mul_neg] using ha

lemma cell (hs : ScaledAxes φ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, ∃ y, ‖y‖ ≤ R ∧ J.EquivMod (φ x) (φ y) := by
  choose m hm hφ using hs
  let R := ∑ i, (m i : ℝ)
  have hR : 0 ≤ R := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hmR (i : Fin d) : (m i : ℝ) ≤ R :=
    single_le_sum (f := fun j => (m j:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  refine ⟨R,hR,fun x => ?_⟩
  have aux (k : ℕ) (hk : k ≤ d) :
      ∃ y, J.EquivMod (φ x) (φ y) ∧ ∀ i : Fin d, i.val < k → |y i| ≤ R := by
    induction k with
    | zero => exact ⟨x,.refl _,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨z,he,hz⟩ := ih (by omega)
      let i : Fin d := ⟨k,hk⟩
      let a := axis i ((m i : ℝ) * ↑(-⌊z i / m i⌋))
      have ha : integral (φ a) := h.axis_multiple (hφ i) _
      refine ⟨G.mul z a,?_,?_⟩
      · rw [h.mul]
        exact he.trans (J.equiv_mul ha _)
      intro j hj
      have hji : j ≤ i := Nat.le_of_lt_succ hj
      have heq : G.mul z a j = z j + a j :=
        G.mul_low (G.level_one z) (G.axis_level _ _) j
          (by have := G.sorted hji;omega)
      rw [heq]
      rcases hji.eq_or_lt with h'|h'
      · subst j
        have hp : 0 < (m i : ℝ) := Nat.cast_pos.mpr (hm i)
        have hv : z i + a i = (m i : ℝ) * Int.fract (z i / m i) := by
          simp only [a,axis_self,Int.cast_neg,Int.fract,mul_sub,mul_div_cancel₀ _ hp.ne']
          ring
        rw [hv,abs_of_nonneg (mul_nonneg hp.le (Int.fract_nonneg _))]
        exact (mul_le_of_le_one_right hp.le (Int.fract_lt_one _).le).trans (hmR i)
      rw [show a j = 0 from if_neg h'.ne,add_zero]
      exact hz j h'
  obtain ⟨y,he,hy⟩ := aux d le_rfl
  exact ⟨y,(pi_norm_le_iff_of_nonneg hR).mpr (fun i =>
    (Real.norm_eq_abs _).le.trans (hy i i.isLt)),he⟩

#print axioms cell
end Filtered
end Cyclic.Sharp.Transfer
