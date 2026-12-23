import OrdersRadixRowCongruence

/-! Scale by the number of candidate cuts. Being too close
to a seam then puts the scaled input within one quarter of an
integer in the residue class assigned to that cut. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {m n U : ℕ} {Ω I : Type} [Fintype Ω] [Fintype I]


def seam (i : Fin m) : ℝ := (i.val:ℝ)/m

def clearance (m : ℕ) : ℝ := 1/(4*(m:ℝ))

lemma seam_bound (i : Fin m) : |seam i| ≤ 1 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [seam,abs_of_nonneg (by positivity),div_le_one hm]
  exact_mod_cast i.isLt.le

lemma seam_witness (i : Fin m) (u : ℝ) (h : ¬ClearAt (seam i) u (clearance m)) :
    ∃ z : ℤ, |(m:ℝ)*u - (↑((i.val:ℤ) + (m:ℤ)*z) : ℝ)| < 1/4 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have he : (m:ℝ)*seam i = i.val := by rw [seam,mul_div_cancel₀ _ hm.ne']
  have hc : (m:ℝ)*clearance m = 1/4 := by unfold clearance; field_simp
  let z := ⌊u-seam i⌋
  let a := rowCut (seam i) u - seam i
  have h0 : 0 ≤ a := by
    unfold a rowCut
    linarith [Int.floor_le (u-seam i)]
  have h1 : a < 1 := by
    unfold a rowCut
    linarith [Int.lt_floor_add_one (u-seam i)]
  have hz : (m:ℝ)*a = m*u - (i.val + (m:ℝ)*z) := by
    unfold a rowCut z
    rw [mul_sub,mul_sub,he]
    ring
  rcases lt_or_ge a (clearance m) with ha|ha
  · refine ⟨z,?_⟩
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,← hz,
      abs_of_nonneg (mul_nonneg hm.le h0)]
    exact (mul_lt_mul_of_pos_left ha hm).trans_eq hc
  have hb : 1-clearance m < a := lt_of_not_ge (fun hle => h ⟨ha,hle⟩)
  refine ⟨z+1,?_⟩
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,abs_lt]
  constructor <;> linarith only [hz,hc, mul_lt_mul_of_pos_left hb hm,
    mul_lt_mul_of_pos_left h1 hm]

#print axioms seam_bound
#print axioms seam_witness

end Cyclic.Orders.Joint.Radix
end
