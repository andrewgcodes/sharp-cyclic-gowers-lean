import OrdersArrayLiftCoordinate

/-! Read the coefficient of each admissible monomial.
Every omitted coefficient vanishes by the degree bound,
so the collection recovers the entire sample map. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d)


abbrev Coordinates (w : Fin d → ℕ) (m : ℕ) := Coeff w m 1 → ℝ

def extract (X : sampleGroup G m) : Coordinates G.w m :=
  fun u => coeff u.val.2 (coordinate G X u.val.1)

lemma outside (X : sampleGroup G m) (a : Fin d) (t : Exponent m)
    (h : ¬ 1 + Finsupp.degree t ≤ G.w a) :
    coeff t (coordinate G X a) = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  change (coordinate G X a).totalDegree < Finsupp.degree t
  have hp := G.positive a
  have hd := coordinate_degree G X a
  omega

theorem extract_injective : Function.Injective (extract G (m:=m)) := by
  intro X Y he
  apply coordinate_injective G
  funext a
  apply MvPolynomial.ext
  intro t
  by_cases ht : 1 + Finsupp.degree t ≤ G.w a
  · exact congrFun he ⟨(a,t),ht⟩
  rw [outside G X a t ht,outside G Y a t ht]

def indices (m : ℕ) : Finset (Coeff G.w m 1) :=
  let _ : Fintype (Coeff G.w m 1) :=
    Fintype.ofEquiv (Slots G.w G.step m 1) (slotEquiv G.degree).symm
  univ

theorem mem_indices (u : Coeff G.w m 1) : u ∈ indices G m := by
  let _ : Fintype (Coeff G.w m 1) :=
    Fintype.ofEquiv (Slots G.w G.step m 1) (slotEquiv G.degree).symm
  exact mem_univ u

#print axioms outside
#print axioms extract_injective
#print axioms mem_indices

end Cyclic.Orders.Joint.ArrayLift
end
