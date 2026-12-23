import OrdersMomentsCubeLift
import OrdersDescentNPBasic

/-! Scalar weighted-circle criterion for arbitrary input groups. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] {e k L d : ℕ} {v : H → ℝ}

theorem NP.line_polynomial (he : 1 ≤ e) (hv : ∀ c : Params (e+1) H, ∃ z : ℤ,
    alt (fun t => v (slot t c)) = (z:ℝ)) :
    (NP.line e he).Polynomial (fun x _ => v x) :=
  weighted_polynomial _ (fun _ => rfl) (fun _ _ => rfl) _ (fun _ => hv)

theorem NP.circle (he : 1 ≤ e) (hL : 1 ≤ L) (hb : ∀ x, |v x| ≤ (2:ℝ)^L)
    (hv : ∀ c : Params (e+1) H, ∃ z : ℤ,
      alt (fun t => v (slot t c)) = (z:ℝ)) : NP e L v := by
  refine ⟨1,hL,NP.line e he,rfl,line_chart he hL,_,line_polynomial he hv,
    ?_,_,Bin.Form.variable_at _ 0,fun _ => rfl⟩
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (Real.norm_eq_abs _).le.trans (hb x)

lemma IntegralLift.toNP (he : 1 ≤ e) (hL : 1 ≤ L) (hv : IntegralLift (e+1) L v) :
    NP e L v := NP.circle he hL hv.1 hv.2.2

lemma IntegralLift.isInteger {r : ℕ} (hr : r ≤ 1) (hv : IntegralLift r L v) (x : H) :
    ∃ z : ℤ, v x = z ∧ |z| ≤ (2:ℤ)^L := by
  suffices ∃ z : ℤ, v x = z by
    obtain ⟨z,hz⟩ := this
    have h := hv.1 x
    rw [hz] at h
    exact ⟨z,hz,by exact_mod_cast h⟩
  rcases Nat.eq_zero_or_pos r with h|h
  · subst r
    obtain ⟨z,hz⟩ := hv.2.2 (0,x)
    rw [← Moments.signed_full] at hz
    exact ⟨z,by simpa [Moments.signed,Moments.slot_eq] using hz⟩
  · have h₁ : r = 1 := by omega
    subst r
    obtain ⟨z,hz⟩ := hv.2.2 (fun _ => x,0)
    rw [← Moments.signed_full] at hz
    change Moments.diff univ v (fun _ : Fin 1 => x,0) = _ at hz
    rw [show (univ : Word 1) = {0} by ext i; simp [Subsingleton.elim i 0],
      Moments.diff_singleton] at hz
    simp only [hv.2.1 h,zero_add,zero_sub] at hz
    exact ⟨-z,by rw [Int.cast_neg,← hz,neg_neg]⟩

#print axioms NP.line_polynomial
#print axioms NP.circle
#print axioms IntegralLift.isInteger
end Cyclic.Orders.Agreement
end
