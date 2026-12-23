import OrdersWeylGridFlagTrim
import OrdersDenomGridRational
import OrdersLowerExactFourSecant
import OrdersReturnNearFourStack

/-! Accounting for repeated differences of rational approximations.
A secant in one slot costs its length bound times the two denominators,
and at most doubles the absolute error. -/
noncomputable section
namespace Cyclic.Orders.Flag.Grid
open Finset Function
open Sharp (eps)
open NearFour NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

variable {k b n p m d r : ℕ} {ζ R x y z : ℝ}

/-- Denominator bit budget after processing k slots. -/
def bits (n b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => 12*n + 2*bits n b k

lemma bits_total (n b k : ℕ) : bits n b k + 12*n = (12*n+b)*2^k := by
  induction k with
  | zero => simp [bits,add_comm]
  | succ k ih =>
    rw [bits,pow_succ,← mul_assoc,← ih]
    ring

lemma bits_upper (n b k : ℕ) : 2^(bits n b k) ≤ (2:ℕ)^((12*n+b)*2^k) := by
  rw [← bits_total]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

def Cost (n b k : ℕ) (ζ x : ℝ) : Prop := DenomGrid.Near (2^(bits n b k)) (2^k*ζ) x

lemma Cost.next (h : Cost n b k ζ x) (hζ : 0 ≤ ζ) : Cost n b (k+1) ζ x := by
  apply HallProof.RatAt.mono (Q:=2^(bits n b k)) (δ:=2^k*ζ) h
  · exact Nat.pow_le_pow_right (by decide) (by rw [bits];omega)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hζ

lemma Cost.diff (hx : Cost n b k ζ x) (hy : Cost n b k ζ y) {j : ℕ}
    (hj : 0 < j) (hj' : j ≤ 2^(12*n)) (he : x-y = j*z) :
    Cost n b (k+1) ζ z := by
  have h := HallProof.RatAt.gap (Q:=2^(bits n b k)) (δ:=2^k*ζ) hx hy hj hj' he
  unfold Cost
  rw [bits,pow_add,Nat.mul_comm 2 (bits n b k),pow_mul _ (bits n b k) 2,
    pow_succ' (2:ℝ),mul_assoc (2:ℝ)]
  exact h

variable [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {Z : ZMod p → Vec m}

lemma secant (hn : 2 ≤ n) (hz : Lifts n Z) (hs : StableGrid n Z)
    (hc : ∀ x, Congruent γ x (Z x)) {s : ZMod p} {P : ZMod p → Prop}
    (hp : eps (n+r+2) ≤ Cube.pr P) (hR : R ≤ eps (2*(12*(n+r+2))+1))
    {v : Vec m} (hv : smallActive γ χ R v) :
    ∃ a, P a ∧ ∃ c, P c ∧ ∃ j : ℕ, 0 < j ∧ j ≤ 2^(12*(n+r+2)) ∧
      edge Z s c - edge Z s a = (j:ℝ) • v := by
  have h : n ≤ n+r+2 := by omega
  exact HallProof.secant (PairProof.lift_up hz h) (PairProof.stable_up hs h) hc
    (hn.trans h) hp (HallProof.small_mono hv hR)

#print axioms secant
#print axioms Cost.diff
end Cyclic.Orders.Flag.Grid
end
