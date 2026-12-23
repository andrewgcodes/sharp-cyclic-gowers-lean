import OrdersShortRawModel

/-! Signed elementary commutators survive the coordinate change
exactly. Their mixed derivatives are the same integers at the identity,
so both height bounds are one. -/
noncomputable section
namespace Cyclic.Orders.Nil.Raw
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d a n k : ℕ}
variable (R : Raw d)

theorem commAxis_eq (h : R.UnitComm) (i j : Fin d) (s t : ℝ) :
    R.model.comm (axis i s) (axis j t) = R.commAxis i j s t := by
  have he := congrArg R.decode (R.encode_commAxis i j s t)
  rw [R.decode_encode] at he
  rw [he]
  rcases h i j with hz|⟨k,hk⟩|⟨k,hk⟩
  · rw [hz,R.decode_zero]
  · rw [hk,R.decode_axis]
  · rw [hk,R.decode_axis]

lemma commAxis_scalar (h : R.UnitComm) (i j k : Fin d) :
    ∃ c : ℝ, (c = 0 ∨ c = 1 ∨ c = -1) ∧
      ∀ s t, R.model.comm (axis i s) (axis j t) k = c * s * t := by
  simp only [R.commAxis_eq h]
  rcases h i j with hz|⟨l,hl⟩|⟨l,hl⟩
  · exact ⟨0,Or.inl rfl,by simp [hz]⟩
  · by_cases he : k = l
    · exact ⟨1,Or.inr (Or.inl rfl),by simp [hl,he]⟩
    exact ⟨0,Or.inl rfl,by simp [hl,axis,he]⟩
  · by_cases he : k = l
    · exact ⟨-1,Or.inr (Or.inr rfl),by simp [hl,he]⟩
    exact ⟨0,Or.inl rfl,by simp [hl,axis,he]⟩

theorem bracket_eq (h : R.UnitComm) (i j k : Fin d) :
    R.model.bracket i j k = R.model.comm (axis i 1) (axis j 1) k := by
  obtain ⟨c,_,hc⟩ := R.commAxis_scalar h i j k
  have ht (a : ℝ) : deriv (fun t : ℝ => a*t) 0 = a := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul a).deriv
  simp only [Model.bracket,hc,ht,mul_one]

theorem heights (h : R.UnitComm) :
    R.model.Rationality 1 ∧ R.model.PresentationHeight 1 := by
  constructor
  · intro i j k
    obtain ⟨c,hc,he⟩ := R.commAxis_scalar h i j k
    rw [R.bracket_eq h,he,mul_one,mul_one]
    rcases hc with rfl|rfl|rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨-1,by norm_num⟩
  · intro i j k
    obtain ⟨c,hc,he⟩ := R.commAxis_scalar h i j k
    rw [he,mul_one,mul_one]
    rcases hc with rfl|rfl|rfl <;> norm_num

#print axioms commAxis_eq
#print axioms bracket_eq
#print axioms heights
end Cyclic.Orders.Nil.Raw
end
