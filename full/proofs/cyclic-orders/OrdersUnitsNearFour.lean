import OrdersUnitsNearFourCompile
import OrdersUnitsNearFourOrbit

/-! Simultaneous quadratic gates for lifted pairs, and the single-input
specialization. Coefficients of the bi-affine forms and of the readout
are arbitrary. One matrix homomorphism covers every congruence sheet. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
open Cyclic.Orders.NearFour.Gate.Compiler
open scoped Classical
set_option autoImplicit false

theorem compile (p : ℕ) {r s d : ℕ} (U : Vec d) (P : BiAffine r s) (Q : Fin d → BiAffine r s) :
    ∃ G : Gate (r+s) d, ∀ R : ℝ, 1 ≤ R → ∀ (z : Vec r) (y : Vec s) (e : Vec d),
      ‖z‖ ≤ R → ‖y‖ ≤ R → ‖e‖ ≤ R → (∀ i, ∃ a : ℤ, e i - (Q i).eval z y = a) →
      ∃ w, ‖w‖ ≤ cost (r+s) d R ∧ Nil.integral (w-G.J (Fin.append z y)) ∧
        G.α (Fin.append z y) w = (p:ℝ)*(P.eval z y + ∑ i, U i*e i) := by
  obtain ⟨G,hG⟩ := compile_form p U (Q := fun i => flatten (Q i))
    (flatten_form P) (fun i => flatten_form _)
  refine ⟨G,?_⟩
  intro R hR z y e hz hy he h
  have hb : ‖Fin.append z y‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hR)).mpr
    intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left];exact (norm_le_pi_norm _ i).trans hz
    | right i => rw [Fin.append_right];exact (norm_le_pi_norm _ i).trans hy
  simpa only [flatten_append] using hG R hR _ e hb he
    (fun i => by rw [flatten_append];exact h i)

theorem compile_one (p : ℕ) {r : ℕ} (c : ℝ) (P : Vec r →ₗ[ℝ] ℝ) :
    ∃ G : Gate r 0, ∀ z, G.α z 0 = (p:ℝ)*(c + P z) := by
  have hp : Form (fun z => c + P z) := (Form.const _).add (Form.linear P id)
  obtain ⟨G,hG⟩ := compile_form p (0 : Vec 0) (Q := fun _ _ => 0) hp (fun _ => Form.const _)
  refine ⟨G,fun z => ?_⟩
  obtain ⟨w,_,_,he⟩ := hG (max 1 ‖z‖) (le_max_left _ _) z 0 (le_max_right _ _)
    (by rw [norm_zero];exact le_max_of_le_left zero_le_one) (fun i => Fin.elim0 i)
  simpa only [Subsingleton.elim w 0,Finset.univ_eq_empty,Finset.sum_empty,add_zero] using he

#print axioms compile
#print axioms compile_one
#print axioms ShearHom.atOne_polynomial
end Cyclic.Orders.NearFour.Gate
end
