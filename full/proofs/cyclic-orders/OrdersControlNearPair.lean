import OrdersControlNearMoment
import OrdersCoordNear
import OrdersPartnersNearPair

/-!
# A probe chosen by one vertex and tested against another

Only the second vertex is random under the inner product-marginal
average. The resulting bound holds uniformly over all choices of the
first vertex, so the entropy cost is paid for just the two vertices.
-/
noncomputable section
namespace Cyclic.Orders.Near
open Finset
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {d R k : ℕ} {H : Type} [AddCommGroup H] [Fintype H]
  {ν : Law (Params d H)} {T t : ℝ}

def exceptional (Z : Word d → H → WhiteSpace R) (T : ℝ) (i j : Word d) (ω : Params d H) :=
  i ≠ j ∧ T < |⟪direction (Z i (slot i ω)),Z j (slot j ω)⟫|

lemma pair_exception (Z : Word d → H → WhiteSpace R) (hT : 0 ≤ T)
    (hz : ∀ v, ‖v‖ = 1 → ∀ j, ν.probability (fun ω =>
      T < |⟪v,Z j (slot j ω)⟫|) ≤ Real.exp (-t))
    {i j : Word d} (hij : i ≠ j) :
    t * ν.probability (fun ω =>
      T < |⟪direction (Z i (slot i ω)),Z j (slot j ω)⟫|) ≤ ν.KL (Law.unif _) + 1 := by
  apply pair_transfer (pair_uniform i j hij)
    (fun z => T < |⟪direction (Z i z.1),Z j z.2⟫|)
  rw [Law.probability,Law.avg_prod]
  refine (ν.map (slot i)).avg_of_le fun x _ => ?_
  rw [Law.avg_map]
  by_cases h : Z i x = 0
  · simpa [h,direction,not_lt.mpr hT] using (Real.exp_pos (-t)).le
  exact hz _ (direction_unit h) j

lemma union_exception (Z : Word d → H → WhiteSpace R) (hT : 0 ≤ T) (ht : 0 ≤ t)
    (hz : ∀ v, ‖v‖ = 1 → ∀ j, ν.probability (fun ω =>
      T < |⟪v,Z j (slot j ω)⟫|) ≤ Real.exp (-t))
    {D : ℝ} (hD : 0 ≤ D) (hkl : ν.KL (Law.unif _) + 1 ≤ D) (i : Word d) :
    t * ν.probability (fun ω => ∃ j, exceptional Z T i j ω) ≤ (Fintype.card (Word d):ℝ)*D := by
  refine (mul_le_mul_of_nonneg_left (Geometric.union_bound ν (exceptional Z T i)) ht).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ => D) ?_).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])
  intro j _
  by_cases hij : i = j
  · simpa [exceptional,hij,Law.probability] using hD
  exact (mul_le_mul_of_nonneg_left (ν.probability_mono (fun _ h => h.2)) ht).trans
    ((pair_exception Z hT hz hij).trans hkl)

lemma face_probe {Z : Word d → H → WhiteSpace R} (hd : k+1 ≤ d)
    (hl : ∀ v ω, 0 < ν.mass ω → low (k+1) (fun i => ⟪v,Z i (slot i ω)⟫))
    (i : Word d) {ω : Params d H} (hω : 0 < ν.mass ω)
    (he : ¬∃ j, exceptional Z T i j ω) :
    ‖Z i (slot i ω)‖ ≤ (Fintype.card (Word d):ℝ)*T := by
  obtain ⟨j,hj,h⟩ := face_large hd (hl (direction (Z i (slot i ω))) ω hω) i
  rw [direction_eval] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (not_lt.mp (fun h' => he ⟨j,hj.symm,h'⟩)) (Nat.cast_nonneg _))

#print axioms pair_exception
#print axioms union_exception
#print axioms face_probe
end Cyclic.Orders.Near
