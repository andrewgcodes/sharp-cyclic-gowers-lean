import OrdersCoefficients
import OrdersReturn

/-! Integral relations for the sharp rank upgrade. The two coefficient
lists are concatenated before taking the projection. Only actual cube
discrepancies in these short integer coordinates are used as pivot rows. -/
noncomputable section
namespace Cyclic.Orders.Companion.Height
open Finset Matrix Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {k L d r j : ℕ}

def liftInt (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ℚ) :=
  AddMonoidHom.mk' Short.rat (fun x y => by funext i; simp [Short.rat])

def includeRight (r d : ℕ) : (Fin d → ℚ) →ₗ[ℚ] (Fin (r+d) → ℚ) where
  toFun v := Fin.append (0 : Fin r → ℚ) v
  map_add' a b := by
    funext i
    cases i using Fin.addCases <;> simp
  map_smul' c a := by
    funext i
    cases i using Fin.addCases <;> simp

lemma include_rat (r : ℕ) (z : Fin d → ℤ) :
    Short.rat (Fin.append (0 : Fin r → ℤ) z) = includeRight r d (Short.rat z) := by
  funext i
  cases i using Fin.addCases <;> simp [Short.rat,includeRight]

lemma rat_alt (v : Word k → Fin d → ℤ) :
    Short.rat (alt v) = alt (fun w => Short.rat (v w)) :=
  Coefficients.alt_map (liftInt d) v

lemma ev_left (U : Fin r → V) (P : Fin d → V) (z : Fin r → ℤ) :
    Fintype.linearCombination ℚ (Fin.append U P) (Short.rat (Fin.append z (0 : Fin d → ℤ))) =
      ev U z := by
  rw [Short.Individual.evaluate_int,← ev,ev_append]
  simp [ev]

lemma ev_right (U : Fin r → V) (P : Fin d → V) (z : Fin d → ℤ) :
    Fintype.linearCombination ℚ (Fin.append U P) (Short.rat (Fin.append (0 : Fin r → ℤ) z)) =
      ev P z := by
  rw [Short.Individual.evaluate_int,← ev,ev_append]
  simp [ev]

lemma alt_le {v : Word k → Fin j → ℤ} (hv : ∀ w i, (v w i).natAbs ≤ 2^L) (i : Fin j) :
    (alt v i).natAbs ≤ 2^(k+L) := by
  rw [alt,Finset.sum_apply]
  apply (Int.natAbs_sum_le _ _).trans
  have hc : (univ : Finset (Word k)).card = 2^k := by
    rw [card_univ,Fintype.card_finset,Fintype.card_fin]
  rw [pow_add,← hc,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro w _
  rw [Pi.smul_apply]
  rcases neg_one_pow_eq_or ℤ w.card with he|he
  · rw [he,one_smul]; exact hv w i
  · rw [he,neg_one_smul,Int.natAbs_neg]; exact hv w i

def rowSize (k r d L : ℕ) := 2+(r+d)+(k+L+1)
def outSize (a : ℕ) := a+(a^5+a)

lemma row_le (v : Word k → Fin (r+d) → ℤ) (hv : ∀ w i, (v w i).natAbs ≤ 2^L)
    (z : Fin d → ℤ) (hz : ∀ i, (z i).natAbs ≤ 2^L) (i : Fin (r+d)) :
    ((alt v - Fin.append (0 : Fin r → ℤ) z) i).natAbs ≤ 2^(rowSize k r d L) := by
  rw [Pi.sub_apply]
  apply (Int.natAbs_sub_le _ _).trans
  have h : (Fin.append (0 : Fin r → ℤ) z i).natAbs ≤ 2^(k+L) :=
    (append_bound (fun _ => by simp) hz i).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  apply (Nat.add_le_add (alt_le hv i) h).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)

lemma projected_le {ι : Type} {a : ℕ} (ha : 2 ≤ a) (hj : j ≤ a) (hl : L ≤ a)
    {Z : ι → Fin j → ℤ} (p : Short.Pivot Z (2^a)) {v : Fin j → ℤ}
    (hv : ∀ i, (v i).natAbs ≤ 2^L) (i : Fin j) :
    ((p.proj *ᵥ v) i).natAbs ≤ 2^(outSize a) := by
  apply (p.proj_vec_le v hv i).trans
  rw [outSize,pow_add,pow_add]
  exact Nat.mul_le_mul (hj.trans Nat.lt_two_pow_self.le)
    (Nat.mul_le_mul (Short.bound_le ha hj le_rfl) (Nat.pow_le_pow_right (by decide) hl))

#print axioms row_le
#print axioms projected_le
end Cyclic.Orders.Companion.Height
end
