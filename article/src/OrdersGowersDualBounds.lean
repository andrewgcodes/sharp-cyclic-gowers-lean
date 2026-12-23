import OrdersGowersHaar
import OrdersGowersDualDefs
import SharpGowersMatrixWeak

/-! The marked vertex gives the dual pairing. It yields both the
lower bound with the dual at the base and the converse estimate with
an arbitrary continuous test there. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


variable (a : ℕ) {F D : G.Readout}

def IsDual (F D : G.Readout) : Prop :=
  ∀ B : G.Readout, G.pairing B D = G.mixed a (fun w => if w=∅ then ⇑B else ⇑F)

lemma dual_conditional
    (h : Conditional G (G.haarCubes a) (fun x => x ∅) (G.dualFn a F) D) :
    G.IsDual a F D := by
  intro B
  rw [h B,mixed]
  exact integral_congr_ae (Eventually.of_forall (G.dualFn_marked a F B))

lemma dual_pairing (hD : G.IsDual a F D) : G.pairing F D = G.meanCube a F := by
  rw [hD F,meanCube]
  simp only [ite_self]

lemma dual_self (hD : G.IsDual a F D) :
    G.mixed a (fun w => if w = ∅ then ⇑D else ⇑F) = ↑(∫ x, ‖D x‖^2 ∂G.haar) := by
  rw [← hD D,pairing,← integral_complex_ofReal]
  simp only [Complex.mul_conj',Complex.ofReal_pow]

lemma dual_lower (hf : ∀ x, ‖F x‖ ≤ 1) (hD : G.IsDual a F D) :
    ‖G.meanCube a F‖^2 ≤ ‖G.mixed a (fun w => if w = ∅ then ⇑D else ⇑F)‖ := by
  rw [← G.dual_pairing a hD,G.dual_self a hD,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have he : Continuous (fun x => F x * conj (D x)) :=
    F.continuous.mul (Complex.continuous_conj.comp D.continuous)
  have hs : Continuous (fun x => ‖D x‖^2) := D.continuous.norm.pow 2
  apply Sharp.MatrixCoeff.norm_mean_sq (by simp)
    (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x
  rw [norm_mul,Complex.norm_conj]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (hf _)) _

lemma dual_bound (hf : ∀ x, ‖F x‖ ≤ 1) (hD : G.IsDual a F D) (B : G.Readout) :
    ‖G.pairing B D‖^(2^a) ≤ ‖G.meanCube a B‖ := by
  let T := fun w : Vertex a => if w=∅ then ⇑B else ⇑F
  have hc (w) : Continuous (T w) := by
    unfold T
    split
    · exact B.continuous
    · exact F.continuous
  rw [hD B]
  refine (G.mixed_cs a hc).trans ?_
  rw [← mul_prod_erase _ _ (mem_univ (∅ : Vertex a)),show T ∅ = ⇑B from if_pos rfl]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro w hw
  rw [show T w = ⇑F from if_neg (mem_erase.mp hw).1]
  exact G.meanCube_unit a hf

#print axioms dual_conditional
#print axioms dual_lower
#print axioms dual_bound

end Cyclic.Orders.Nil.Model
end
