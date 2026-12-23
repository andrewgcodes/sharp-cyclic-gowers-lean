import OrdersArrayLiftExtract

/-! Reconstruct each coordinate from a free vector of
admissible coefficients. The support condition follows
from the bound on the degree in its index. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d)


def rebuild (c : Coordinates G.w m) (a : Fin d) : MvPolynomial (Fin m) ℝ :=
  ∑ u ∈ indices G m, monomial u.val.2 (if u.val.1 = a then c u else 0)

lemma rebuild_coeff (c : Coordinates G.w m) (u : Coeff G.w m 1) :
    coeff u.val.2 (rebuild G c u.val.1) = c u := by
  rw [rebuild,coeff_sum,sum_eq_single_of_mem u (mem_indices G u)]
  · rw [coeff_monomial,if_pos rfl,if_pos rfl]
  intro v _ hv
  rw [coeff_monomial]
  by_cases he : v.val.2 = u.val.2
  · have hn : v.val.1 ≠ u.val.1 := fun h => hv (Subtype.ext (Prod.ext h he))
    rw [if_pos he,if_neg hn]
  rw [if_neg he]

theorem rebuild_degree (c : Coordinates G.w m) (a : Fin d) :
    (rebuild G c a).totalDegree ≤ G.w a - 1 := by
  rw [totalDegree]
  apply Finset.sup_le
  intro t ht
  change Finsupp.degree t ≤ G.w a - 1
  by_contra! hh
  apply mem_support_iff.mp ht
  rw [rebuild,coeff_sum]
  refine sum_eq_zero fun u _ => ?_
  rw [coeff_monomial]
  by_cases he : u.val.2 = t
  · have hn : u.val.1 ≠ a := by
      intro ha
      have hu := u.property
      rw [he,ha] at hu
      omega
    rw [if_pos he,if_neg hn]
  rw [if_neg he]

def realize (c : Coordinates G.w m) : sampleGroup G m :=
  ⟨fun z => G.ofVec (fun a => eval z (rebuild G c a)),
    fun a => ⟨rebuild G c a,rebuild_degree G c a,fun _ => rfl⟩⟩

theorem extract_realize (c : Coordinates G.w m) : extract G (realize G c) = c := by
  funext u
  have he : coordinate G (realize G c) u.val.1 = rebuild G c u.val.1 :=
    coordinate_unique G _ _ _ (fun _ => rfl)
  rw [extract,he,rebuild_coeff]

def chart (m : ℕ) : sampleGroup G m ≃ Coordinates G.w m where
  toFun := extract G
  invFun := realize G
  left_inv X := extract_injective G (extract_realize G (extract G X))
  right_inv := extract_realize G

#print axioms rebuild_coeff
#print axioms rebuild_degree
#print axioms extract_realize

end Cyclic.Orders.Joint.ArrayLift
end
