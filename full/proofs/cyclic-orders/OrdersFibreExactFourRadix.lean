import OrdersFibreExactFourNarrowDefs
import OrdersFibreExactFourCenter

/-! If every consecutive power has a small representative, multiplication
by the radix has no carries. Applying this after division gives both
a very small lifted step and the exact division identity. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d : ℕ}

namespace Radix
variable {M J Q : ℕ} {δ : ℝ} {U : Fin d → ZMod p}

lemma chain [NeZero p] (x : ZMod p) (hδ : M * δ < (1:ℝ)/2)
    (h : ∀ j ≤ J, |center (M^j • x)| ≤ δ) :
    center (M^J • x) = (M:ℝ)^J * center x := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_smul,center_nsmul,pow_succ',mul_assoc,ih (fun i hi => h i (by omega))]
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (h _ (Nat.le_succ _)) (Nat.cast_nonneg _)).trans_lt hδ

lemma narrow [NeZero p] (x : ZMod p) (hm : 0 < M) (hδ : M * δ < (1:ℝ)/2)
    (h : ∀ j ≤ J, |center (M^j • x)| ≤ δ) :
    |center x| ≤ 1 / (M:ℝ)^J := by
  have he := center_bound (M^J • x)
  rw [chain x hδ h, abs_mul,abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)^J)] at he
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact he.trans (by norm_num)

def expand [Fact (Nat.Prime p)] (U : Fin d → ZMod p) (Q M J : ℕ) :
    Fin (d * (J+1)) → ZMod p := fun i =>
  let v : Fin d × Fin (J+1) := finProdFinEquiv.symm i
  M^v.2.val • (U v.1 * (Q : ZMod p)⁻¹)

variable [Fact (Nat.Prime p)]

lemma at_level (U : Fin d → ZMod p) (M Q J : ℕ) (i : Fin d) (j : Fin (J+1)) (y : ZMod p) :
    expand U Q M J (finProdFinEquiv (i,j)) * y =
      M^j.val • (U i * ((Q : ZMod p)⁻¹ * y)) := by
  simp only [expand,Equiv.symm_apply_apply,smul_mul_assoc,mul_assoc]

lemma divided (hm : 0 < M) (hδ : M * δ < (1:ℝ)/2) (hQ : 0 < Q) (hQp : Q < p)
    (hQM : Q ≤ M) {y : ZMod p} (hy : Bohr (expand U Q M J) δ y) :
    Bohr U (M*δ) y ∧ ∃ u : ZMod p, Bohr U (1/(M:ℝ)^J) u ∧ y = Q • u ∧
      ∀ i, center (U i*y) = (Q:ℝ) * center (U i*u) := by
  let u := (Q:ZMod p)⁻¹ * y
  have hn : (Q : ZMod p) ≠ 0 := by
    intro h
    have he := ZMod.val_natCast_of_lt hQp
    rw [h,ZMod.val_zero] at he
    omega
  have he : y = Q • u := by rw [nsmul_eq_mul]; exact (mul_inv_cancel_left₀ hn y).symm
  have hs (i : Fin d) (j : ℕ) (hj : j ≤ J) : |center (M^j • (U i*u))| ≤ δ := by
    have hv := hy (finProdFinEquiv (i,⟨j,Nat.lt_succ_of_le hj⟩))
    rw [at_level] at hv
    exact hv
  have hsmall (i : Fin d) : |(Q:ℝ) * center (U i*u)| ≤ M * δ := by
    have h := hs i 0 (Nat.zero_le _)
    rw [pow_zero,one_smul] at h
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (Nat.cast_le.mpr hQM) h (abs_nonneg _) (Nat.cast_nonneg _)
  have hl (i : Fin d) : center (U i*y) = (Q:ℝ)*center (U i*u) := by
    rw [he,mul_smul_comm]
    exact center_nsmul Q _ ((hsmall i).trans_lt hδ)
  exact ⟨fun i => (hl i).symm ▸ hsmall i,u,fun i => narrow _ hm hδ (hs i),he,hl⟩

end Radix
#print axioms Radix.divided
end Cyclic.Orders.NearFour.Exact
end
