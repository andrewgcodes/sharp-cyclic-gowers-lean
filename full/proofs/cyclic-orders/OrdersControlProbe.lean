import OrdersControlMoment
import OrdersControlPaley

/-!
# Testing the spaces attached to a single derivative

The orthonormal bases may depend on the derivative and the law, but
are fixed before one tests a point of the slot marginal. The number
of scalar tests counts only the listed spaces for this derivative.
-/
noncomputable section
namespace Cyclic.Orders.Geometric
open Finset Module
open scoped Classical RealInnerProductSpace
set_option autoImplicit false
variable {Ω : Type} [Fintype Ω] {R L N : ℕ}
  {S : Submodule ℝ (WhiteSpace R)} {T : ℝ}

def probe (S : Submodule ℝ (WhiteSpace R)) (a : Fin (finrank ℝ S)) : WhiteSpace R :=
  (stdOrthonormalBasis ℝ S a).val

lemma probe_norm (a : Fin (finrank ℝ S)) : ‖probe S a‖ = 1 :=
  (stdOrthonormalBasis ℝ S).norm_eq_one a

lemma probe_sq {x : WhiteSpace R} (h : x ∈ S) :
    ∑ a, ⟪probe S a,x⟫^2 = ‖x‖^2 :=
  parseval (stdOrthonormalBasis ℝ S) ⟨x,h⟩

def fails (S : Submodule ℝ (WhiteSpace R)) (T : ℝ) (x : WhiteSpace R) :=
  ∃ a, T < |⟪probe S a,x⟫|

def missed (W : Fin L → Submodule ℝ (WhiteSpace R)) (T : ℝ) (x : WhiteSpace R) :=
  ∃ t, fails (W t) T x

lemma missed_norm {W : Fin L → Submodule ℝ (WhiteSpace R)} (hw : ∀ t, finrank ℝ (W t) ≤ N)
    {x y : WhiteSpace R} (h : ∃ t, y-x ∈ W t) (hx : ¬ missed W T x) (hy : ¬ missed W T y) :
    ‖y-x‖^2 ≤ (N:ℝ)*(2*T)^2 := by
  obtain ⟨t,ht⟩ := h
  rw [← probe_sq ht]
  have he (a : Fin (finrank ℝ (W t))) :
      ⟪probe (W t) a,y-x⟫^2 ≤ (2*T)^2 := by
    rw [← sq_abs,inner_sub_right]
    have h₁ : |⟪probe (W t) a,y⟫| ≤ T := not_lt.mp fun h => hy ⟨t,a,h⟩
    have h₂ : |⟪probe (W t) a,x⟫| ≤ T := not_lt.mp fun h => hx ⟨t,a,h⟩
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)) _
  refine (sum_le_sum fun a _ => he a).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hw t)) (sq_nonneg _)

lemma missed_tail (ν : Law Ω) (Z : Ω → WhiteSpace R) {η : ℝ} (hη : 0 ≤ η)
    (hz : ∀ v, ‖v‖ = 1 → ν.probability (fun ω => T < |⟪v,Z ω⟫|) ≤ η)
    {W : Fin L → Submodule ℝ (WhiteSpace R)} (hw : ∀ t, finrank ℝ (W t) ≤ N) :
    ν.probability (fun ω => missed W T (Z ω)) ≤ (L:ℝ)*N*η := by
  have ht (t : Fin L) : ν.probability (fun ω => fails (W t) T (Z ω)) ≤ (N:ℝ)*η := by
    refine (union_bound ν (fun a ω => T < |⟪probe (W t) a,Z ω⟫|)).trans ?_
    refine (sum_le_sum fun a _ => hz _ (probe_norm a)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hw t)) hη
  refine (union_bound ν (fun t ω => fails (W t) T (Z ω))).trans ?_
  refine (sum_le_sum fun t _ => ht t).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

#print axioms missed_norm
#print axioms missed_tail
end Cyclic.Orders.Geometric
