import OrdersTallReverse

/-! Corrections on the second axis agree on
congruent labels, so integrality survives on both axes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open NearFour.Exact.Axis
open NearFour
variable [Scale]
open NearFour.Exact.BothAxes (lifts_le rank_map rank_difference rank_coord firstCost rev rev_pr turn turn_eval stage residual plus eval_plus pass)
variable {p r s d t A C E r₁ s₁ r₂ s₂ m n : ℕ} {I : Type}


variable [NeZero p] {D D₁ D₂ : Domain p}
  {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Z₁ : ZMod p → Vec r₁} {Y₁ : ZMod p → Vec s₁}
  {Z₂ : ZMod p → Vec r₂} {Y₂ : ZMod p → Vec s₂}
  {Q : I → BiAffine r s} {P P₁ P₂ : Finset I} {i₀ i₁ : I}
  {B U : I → BiAffine r₁ s₁} {B₂ U₂ : I → BiAffine s₂ r₂}

variable (ho : AxisOutput C t D Z Y Q P D₁ Z₁ Y₁ P₁ i₀ B U)
    (hp : AxisOutput E t (rev D₁) Y₁ Z₁ (fun i => turn (B i)) P₁ D₂ Y₂ Z₂ P₂ i₁ B₂ U₂)

include ho hp in
theorem both (i : I) (hi : i ∈ P₂) :
    LocalIntegral (stage C E*t^wordExp) (rev D₂) Z₂ Y₂ (turn (B₂ i)) := by
  have hC : C*t^wordExp ≤ stage C E*t^wordExp := Nat.mul_le_mul_right _ (by unfold stage;omega)
  have hE : E*t^wordExp ≤ stage C E*t^wordExp := Nat.mul_le_mul_right _ (by unfold stage;omega)
  constructor
  · intro a a' x ha ha' hx he
    rw [turn_eval,turn_eval]
    exact hp.vertical x hx a a' ha ha' (he.trans (eps_le hE)) i hi
  intro a x x' ha hx hx' he
  have hy : ‖Y₁ x-Y₁ x'‖ ≤ eps (C*t^wordExp) :=
    (hp.l_ext.2 x x').trans (he.trans (eps_le hC))
  have h₁ : R D₁ x := by obtain ⟨b,hb⟩ := hx; exact ⟨b,hp.subset _ hb⟩
  have h₂ : R D₁ x' := by obtain ⟨b,hb⟩ := hx'; exact ⟨b,hp.subset _ hb⟩
  have h₃ : L D₁ a := by obtain ⟨b,hb⟩ := ha; exact ⟨b,hp.subset _ hb⟩
  have hv (b) (hb : R (rev D₁) b) (j) (hj : j ∈ P₁) :
      Whole (value Y₁ Z₁ (fun i => turn (B i)) x b j -
        value Y₁ Z₁ (fun i => turn (B i)) x' b j) := by
    simp only [value,turn_eval]
    exact ho.vertical b hb x x' h₁ h₂ hy _ hj
  have hh := hp.same x x' hx hx' hv a i
  rw [turn_eval,turn_eval]
  change Whole (value Y₂ Z₂ B₂ x a i - value Y₂ Z₂ B₂ x' a i)
  rw [hp.equation,hp.equation,hh,sub_sub_sub_cancel_right,sub_sub_sub_comm]
  exact whole_sub (hv a h₃ i (hp.subtests hi)) (hv a h₃ i₁ (hp.subtests hp.pivot))

include ho hp in
theorem correction (ht : 2 ≤ t) (i : I) :
    ∃ W : BiAffine r₂ s₂, ∀ a x, rev D₂ (a,x) →
      |W.eval (Z₂ a) (Y₂ x)| ≤ (2:ℝ)^(stage C E*t^wordExp) ∧
      value Z Y Q a x i - value Z Y Q a x i₁ =
        (turn (B₂ i)).eval (Z₂ a) (Y₂ x) + W.eval (Z₂ a) (Y₂ x) := by
  obtain ⟨M,hM⟩ := hp.r_ext.1
  obtain ⟨N,hN⟩ := hp.l_ext.1
  refine ⟨plus (pull (minus (U i) (U i₁)) M N) (turn (U₂ i)),fun a x ha => ?_⟩
  rw [eval_plus,eval_pull,hM,hN,eval_minus,turn_eval]
  have h : L D₁ a := ⟨x,hp.subset _ ha⟩
  constructor
  · have hb : |(-value Y₂ Z₂ U₂ x a i)| ≤ (2:ℝ)^(E*t^wordExp) := by
      rw [abs_neg];exact hp.bound x ⟨a,ha⟩ a i
    have hw := three ht (ho.bound a h x i) (ho.bound a h x i₁) hb
    rw [sub_neg_eq_add] at hw
    exact hw
  rw [turn_eval]
  have he := hp.equation x a i
  simp only [value,turn_eval] at he
  have h₁ := ho.equation a x i
  have h₂ := ho.equation a x i₁
  simp only [value] at h₁ h₂ ⊢
  linarith only [he,h₁,h₂]

#print axioms both
#print axioms correction

end Cyclic.Orders.Joint.Tall
end
