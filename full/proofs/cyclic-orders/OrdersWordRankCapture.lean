import OrdersWordRankCommon

/-! Turn limited sum growth into one actual integer
progression of the prescribed side length. Its word is a function
of the input value even when the original data are indexed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Packing
open Finset Sharp
open Cube (pr)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n k m t a : ℕ} {V X : Type} [AddCommGroup V]


variable [Fintype X] [Nonempty X]

lemma divide_real {b : ℕ} (hb : 1 ≤ b) {y : ℝ} {P : Fin d → ℝ} {z : Fin d → ℤ}
    (he : b • y = ev P z) : y = ev (fun i => (b:ℝ)⁻¹ * P i) z := by
  rw [nsmul_eq_mul] at he
  calc
    y = (b:ℝ)⁻¹ * ev P z := by
      rw [← he,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb))]
    _ = _ := by
      simp only [ev,mul_sum,zsmul_eq_mul,mul_left_comm]

theorem capture (f : X → ℝ) (A : ℝ → Prop) (h : Limited n (k+1) A)
    (E : X → Prop) (hp : eps t ≤ pr E) (D : ℕ) (hD : 1 ≤ D)
    (hf : ∀ x, E x → A (D • f x)) :
    ∃ d ≤ k, ∃ (P : Fin d → ℝ) (z : ℝ → Fin d → ℤ) (S : X → Prop),
      (∀ y j, (z y j).natAbs ≤ 2^n) ∧ (∀ x, S x → E x) ∧ eps (t+n) ≤ pr S ∧
      ∀ x, S x → f x = ev P (z (f x)) := by
  obtain ⟨d,hd,P,_,hP⟩ := generate A h
  obtain ⟨b,z,S,hb,_,hz,hS,hμ,he⟩ := common (fun x => D • f x) A P hP E hp hf
  refine ⟨d,by omega,fun i => ((b*D:ℕ):ℝ)⁻¹ * P i,fun y => z (D • y),S,fun _ => hz _,hS,hμ,?_⟩
  intro x hx
  apply divide_real (Nat.mul_pos hb hD)
  rw [mul_smul]
  exact he x hx

#print axioms capture
end Cyclic.Orders.Joint.Packing
end
