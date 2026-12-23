import OrdersRectNearFourSample

/-! Elementary operations on integer boxes. Subtracting two elements
on the same list adds one bit to the side, preserving every generator. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Three
open Finset Denom.Exact
set_option autoImplicit false

variable {a b d e : ℕ} {P : Fin d → ℝ} {x y : ℝ}

lemma box_neg (hx : IBox b P x) : IBox b P (-x) := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨-z,fun i => by simpa only [Pi.neg_apply,Int.natAbs_neg] using hz i,by simp [ev]⟩

lemma box_add (hx : IBox b P x) (hy : IBox b P y) : IBox (b+1) P (x+y) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  refine ⟨z+w,fun i => ?_,?_⟩
  · rw [pow_succ,mul_two,Pi.add_apply]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hz i) (hw i))
  · simp only [ev,Pi.add_apply,add_smul,sum_add_distrib]

lemma box_sub (hx : IBox b P x) (hy : IBox b P y) : IBox (b+1) P (x-y) := by
  rw [sub_eq_add_neg]
  exact box_add hx (box_neg hy)

lemma box_pad (h : d ≤ e) (P : Fin d → ℝ) :
    ∃ Q : Fin e → ℝ, ∀ b x, IBox b P x → IBox b Q x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨Fin.append P (0 : Fin k → ℝ),fun b x hx => ?_⟩
  simpa only [add_zero] using hx.append (IBox.zero (0 : Fin k → ℝ) b)

#print axioms box_sub
#print axioms box_pad
end Cyclic.Orders.NearFour.Three
end
