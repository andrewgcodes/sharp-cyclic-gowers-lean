import OrdersArrayLiftJoint

/-! A monomial using the full degree in the sample
variables has constant coefficient in the live variable.
At a normalized origin each such coefficient vanishes. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Nil (curveGrading)
open Finsupp (degree)
variable {l : ℕ}
variable {X : ℤ × Sample m → Vec d}


lemma live_constant {f : ℤ → ℝ} (h : curveGrading.deg 0 f) (x : ℤ) :
    f x = f 0 := by
  obtain ⟨p,hp,he⟩ := h
  rw [he x,he 0,Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp),
    Polynomial.eval_C,Polynomial.eval_C]

lemma JointDegree.top_zero {P : Series m} (h : JointDegree k P)
    (hz : P 0 = 0) (t : Exponent m) (ht : k ≤ degree t) (x : ℤ) :
    coeff t (P x) = 0 := by
  have hd := h.2 t
  rw [Nat.sub_eq_zero_of_le ht] at hd
  exact (live_constant hd x).trans (by rw [hz,coeff_zero])

theorem JointDegree.drop {P : Series m} (h : JointDegree k P)
    (hz : P 0 = 0) (x : ℤ) : (P x).totalDegree ≤ k - 1 := by
  rw [totalDegree]
  refine Finset.sup_le fun a ha => ?_
  change degree a ≤ k-1
  by_contra! he
  exact mem_support_iff.mp ha (h.top_zero hz a (by omega) x)

theorem sample_family (hx : JointFamily w X) (hz : ∀ z, X (0,z) = 0)
    (x : ℤ) : Family w (fun z => X (x,z)) := by
  intro a
  obtain ⟨P,hp,he⟩ := hx a
  have h0 : P 0 = 0 := by
    apply MvPolynomial.funext
    intro z
    have hv : eval z (P 0) = X (0,z) a := he (0,z)
    rw [hv,hz,map_zero]
    rfl
  exact ⟨P x,hp.drop h0 x,fun z => he (x,z)⟩

#print axioms live_constant
#print axioms JointDegree.top_zero
#print axioms JointDegree.drop
#print axioms sample_family

end Cyclic.Orders.Joint.ArrayLift
end
