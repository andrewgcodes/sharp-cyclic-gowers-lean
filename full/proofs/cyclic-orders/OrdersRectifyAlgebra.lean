import OrdersRectify

/-! Costs of bounded-depth combinations of admissible errors.
The multipliers in the two hypotheses are allowed to differ. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {N : ℕ} {x y : G} {S : ℝ}
namespace Admissible

omit [NormedSpace ℝ E] in
theorem mono (hx : Admissible π M R x) (hn : M ≤ N) (hs : R ≤ S) :
    Admissible π N S x := by
  obtain ⟨k,h,hk,he⟩ := hx
  exact ⟨k,h,hk.trans hn,he.mono hs⟩

omit [NormedSpace ℝ E] in
theorem neg (hx : Admissible π M R x) : Admissible π M R (-x) := by
  obtain ⟨k,h,hk,he⟩ := hx
  exact ⟨k,h,hk,by rw [smul_neg];exact he.neg⟩

omit [NormedSpace ℝ E] in
theorem add (hx : Admissible π M R x) (hy : Admissible π N S y) :
    Admissible π (M*N) (N*R+M*S) (x+y) := by
  obtain ⟨a,ha,hA,hu⟩ := hx
  obtain ⟨b,hb,hB,hv⟩ := hy
  have h₁ : 0 ≤ R := by obtain ⟨v,h,_⟩ := hu; exact (norm_nonneg _).trans h
  have h₂ : 0 ≤ S := by obtain ⟨v,h,_⟩ := hv; exact (norm_nonneg _).trans h
  refine ⟨a*b,Nat.mul_pos ha hb,Nat.mul_le_mul hA hB,?_⟩
  rw [smul_add,mul_smul,mul_smul,smul_comm a b x]
  exact ((hu.nsmul b).add (hv.nsmul a)).mono
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) h₁)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) h₂))

omit [NormedSpace ℝ E] in
theorem sub (hx : Admissible π M R x) (hy : Admissible π N S y) :
    Admissible π (M*N) (N*R+M*S) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

omit [NormedSpace ℝ E] in
theorem times (hx : Admissible π M R x) (m : ℕ) :
    Admissible π M (m*R) (m • x) := by
  obtain ⟨a,ha,hA,hu⟩ := hx
  exact ⟨a,ha,hA,by rw [smul_comm];exact hu.nsmul _⟩

end Admissible
end Cyclic.Orders.Joint.Rectify
end
