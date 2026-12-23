import OrdersArrayLiftCorrection

/-! The normalization uses just the value at the live
origin. The full family is recovered on integer samples
by a bounded left translation and a free right lattice
correction. The origin need not be a chosen sample. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {P : MvPolynomial (Fin m) ℝ}
variable (G : Model d) {X : Sample m → Vec d}


def normalize (B I V : Sample m → Vec d) (z : Sample m) :=
  G.mul (G.inv (B z)) (G.mul (V z) (I z))

theorem normalized_origin (hx : Filtered G.w 0 X) :
    ∃ B I : Sample m → Vec d, Filtered G.w 0 B ∧ Filtered G.w 0 I ∧
      (∀ z, Nil.integral z → Nil.integral (I z)) ∧
      (∀ a, Small (G.w a) (fun z => B z a)) ∧
      (∀ z, normalize G B I X z = 0) ∧
      ∀ (V : Sample m → Vec d) z, Nil.integral z →
        G.EquivMod (V z) (G.mul (B z) (normalize G B I V z)) := by
  obtain ⟨B,I,hb,hi,hz,he,hr⟩ := reduce_through G hx (G.step+1)
  refine ⟨B,I,hb,hi,hz,fun a => hr a (Nat.lt_succ_of_le (G.degree a)),?_,?_⟩
  · intro z
    rw [normalize,← he,G.inv_mul]
  intro V z h
  rw [normalize,G.mul_inv_cancel]
  exact G.equiv_mul (hz z h) _

lemma normalized_degree {B I V : Sample m → Vec d}
    (hb : Filtered G.w 0 B) (hi : Filtered G.w 0 I) (hv : Filtered G.w 0 V) :
    Filtered G.w 0 (normalize G B I V) :=
  filtered_mul G (filtered_inv G hb) (filtered_mul G hv hi)

#print axioms normalized_origin
#print axioms normalized_degree

end Cyclic.Orders.Joint.ArrayLift
end
