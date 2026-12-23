import OrdersSlideTelescope

/-! Scale once to put the residual in the small ball.
The closed span argument uses unbounded scalar multiples,
while every test still has the same short horizon. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

theorem exact_span (h : Test.Sparse A z q J) (ho : A o = 0) (hk : J+2 ≤ 2^k)
    (hq : horizon k s ≤ q) (hf : F o = 0)
    (hz : ∀ w, Tests A q w → eval F w = 0) : F ∈ space A s := by
  let a := eps s / (‖F‖ + 1)
  have ha : 0 < a := div_pos (eps_pos _) (by positivity)
  have h₀ : (a • F) o = 0 := by simp [hf]
  have h₁ (w) (hw : Tests A q w) : eval (a • F) w = 0 := by rw [eval_scaled,hz _ hw,mul_zero]
  have hb (i : I) : |(a • F) i| ≤ eps s := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha,← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((norm_le_pi_norm F i).trans
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))) ha.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  have hm := small_mem hb (multiple h ho hk hq h₀ h₁)
  have ht := (space A s).smul_mem a⁻¹ hm
  rwa [inv_smul_smul₀ ha.ne'] at ht

theorem basis (A : I → Z m) (s : ℕ) :
    ∃ (r : ℕ) (v : Fin r → I → ℝ), (∀ j, v j ∈ Small A s) ∧ LinearIndependent ℝ v ∧
      ∀ F ∈ space A s, ∃ c : Vec r, F = ∑ i, c i • v i := by
  obtain ⟨V,hV,he,hi⟩ := exists_linearIndependent ℝ (Small A s)
  let _ := hi.finite
  let _ := Fintype.ofFinite ↥V
  let e := (Fintype.equivFin ↥V).symm
  let v := Subtype.val ∘ e
  refine ⟨_,v,fun i => hV (e i).property,hi.comp e e.injective,?_⟩
  intro F h
  have hv : Set.range v = V := by rw [show v = Subtype.val ∘ e from rfl,
    Set.range_comp,e.surjective.range_eq,Set.image_univ,Subtype.range_val]
  have hh : F ∈ Submodule.span ℝ (Set.range v) := by rw [hv,he];exact h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hh
  exact ⟨c,hc.symm⟩

#print axioms exact_span
#print axioms basis
end Cyclic.Orders.Joint.Slide
end
