import OrdersDescentNPCost
import OrdersCoefficientsDefs
import OrdersCoefficientsMetric

/-! Provenance in the original list preserves genuine models, since all
rational scalars, including the common denominator, go into the readout. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Denom.Exact Coefficients
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {b d e L r : ℕ} {P : Fin d → H → ℝ}
    {f : H → ℝ} {S : Finset (H → ℝ)}

omit [AddCommGroup H] in
theorem rbox_combination (h : RBox b P f) : ∃ q : Fin d → ℚ, f = ∑ i, q i • P i := by
  obtain ⟨D,z,hD,_,_,he⟩ := h
  rw [← Nat.cast_smul_eq_nsmul ℚ] at he
  refine ⟨fun i => (D:ℚ)⁻¹ * z i, ?_⟩
  calc
    _ = (D:ℚ)⁻¹ • ev P z := by
      rw [← he,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hD.ne')]
    _ = _ := by simp only [ev,Finset.smul_sum,mul_smul,Int.cast_smul_eq_zsmul]

theorem NP.of_rbox (h : RBox b P f) (hP : ∀ i, NP e L (P i)) : NP e (d*L) f := by
  obtain ⟨q, rfl⟩ := rbox_combination h
  simpa only [Fintype.card_fin] using NP.qcombination hP q

theorem NP.of_uses (h : Uses b S f) (hS : ∀ g ∈ S, NP e L g) : NP e (b*L) f := by
  obtain ⟨m,hm,Q,hQ,hf⟩ := h
  exact (NP.of_rbox hf (fun i => hS _ (hQ i))).mono (Nat.mul_le_mul_right _ hm)

theorem npBalls_of_rbox (h : RBox b P f) (hP : ∀ i, (npBalls H e L).near r (P i)) :
    (npBalls H e L).near (d*r) f := by
  obtain ⟨q,rfl⟩ := rbox_combination h
  simpa only [Fintype.card_fin] using npBalls_combination hP q

theorem npBalls_of_uses (h : Uses b S f) (hS : ∀ g ∈ S, (npBalls H e L).near r g) :
    (npBalls H e L).near (b*r) f := by
  obtain ⟨m,hm,Q,hQ,hf⟩ := h
  exact (npBalls H e L).mono (Nat.mul_le_mul_right _ hm)
    (npBalls_of_rbox hf fun i => hS _ (hQ i))

lemma int_bound {x : ℤ} (hx : x.natAbs ≤ 2^b) : |x| ≤ (2:ℤ)^b := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hx

theorem NP.diagonal (hb : 1 ≤ b) (hP : ∀ i, NP e L (P i))
    (a : H → Fin d → ℤ) (ha : ∀ x i, (a x i).natAbs ≤ 2^b) :
    NP (e+1) (d*(L+b)) (fun x => ev P (a x) x) := by
  have h := NP.sum (F := fun i x => (a x i : ℝ) * P i x)
    (fun i => (hP i).integer_mul hb (fun x => a x i) (fun x => int_bound (ha _ _)))
  simpa only [ev,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul (α := ℝ),Fintype.card_fin] using h

theorem NP.diagonal_scalar (hb : 1 ≤ b) (Q : Fin d → ℝ)
    (a : H → Fin d → ℤ) (ha : ∀ x i, (a x i).natAbs ≤ 2^b) :
    NP 1 (d*b) (fun x => ev Q (a x)) := by
  have h := NP.diagonal (P := fun i (_ : H) => Q i) hb
    (fun i => NP.const H 0 0 (Q i)) a ha
  simpa only [zero_add,ev,Finset.sum_apply,Pi.smul_apply] using h

#print axioms NP.of_uses
#print axioms npBalls_of_uses
#print axioms NP.diagonal
#print axioms NP.diagonal_scalar
end Cyclic.Orders.Agreement
end
