import OrdersPolarFreeze

/-! Transfer popular fourth mass to one family of
translated cubes with every vertex marked. The output cost
is linear in the initial bit budget for fixed order. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
open Cyclic.Orders.Flag.Weights
open NearFour.Exact (Kernel)
variable [Fact (Nat.Prime p)] {w : ZMod p → ℝ} {f : ZMod p → ℂ}


def diagonalCost (r : ℕ) := 153*(2^r*copiesDiag r)+253

lemma diagonal_cost (r : ℕ) (hj : 2 ≤ j) :
    let l := (2*j+1)*(2^r*copiesDiag r)
    l+2+25*(2*(l+2)+6)+1 ≤ diagonalCost r*j := by
  intro l
  have h : l ≤ 3*(2^r*copiesDiag r)*j :=
    (Nat.mul_le_mul_right _ (show 2*j+1 ≤ 3*j by omega)).trans_eq (by ring)
  rw [diagonalCost,add_mul,mul_assoc 153]
  rw [mul_assoc 3] at h
  omega

theorem transfer_marked (hr : 0 < r) (hp : r < p) (hj : 2 ≤ j)
    (hd : m+d ≤ 2^j) (hf : Bdd f) (E : X p r → Prop) (V : X p r → Vec m →ₗ[ℝ] ℝ)
    (hs : Strong j (marked E f) γ χ V) :
    ∃ (a : X p r) (b : Fin (copiesDiag r) → ZMod p),
      Strong (diagonalCost r*j) (marked (active E a b (commonSlope r)) f)
        γ χ (phase V a b (commonSlope r)) := by
  let P := 2^r*copiesDiag r
  let l := (2*j+1)*P
  let n := 2*(l+2)+6
  have hP : 1 ≤ P := Nat.mul_pos (by positivity) (pow_pos (Nat.factorial_pos _) _)
  have hl : 2*j+1 ≤ l := Nat.le_mul_of_pos_right _ hP
  have hd' := hd.trans (Nat.pow_le_pow_right (by decide) (by omega : j ≤ l))
  have hw := NearFour.Exact.ProductKernel.good_kernel (by unfold n;omega : 2 ≤ n)
    (hd'.trans (Nat.pow_le_pow_right (by decide) (by unfold n;omega))) (Fin.append γ χ)
  have hlow := score_lower hw (marked_bound E hf)
    ((Nat.le_add_right _ _).trans hd) (by unfold n;omega) hs
  rw [← masked_score] at hlow
  obtain ⟨a,b,h⟩ := freeze_marked hr hp γ hw.pos hw.mean hf E V
  have hu : eps l ≤ maskedMean γ (NearFour.Exact.ProductKernel.kernel (Fin.append γ χ) n) f (active E a b (commonSlope r)) (phase V a b (commonSlope r)) := by
    rw [show l=(2*j+1)*P from rfl,eps_pow]
    exact (pow_le_pow_left₀ (eps_pos _).le (hlow.trans (le_abs_self _)) P).trans h
  rw [masked_score] at hu
  exact ⟨a,b,(score_upper hw (marked_bound _ hf) hd' le_rfl hu).mono (diagonal_cost r hj)⟩

#print axioms diagonal_cost
#print axioms transfer_marked

end Cyclic.Orders.Joint.Polarize
end
