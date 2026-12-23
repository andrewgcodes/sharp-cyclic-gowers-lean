import OrdersMetricReadSurface

/-! The hidden list costs a constant times the product
of the bit scale and the rank enlargement. This fits the
dimension threshold of the metric lift for all large scales. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open ScaledPair (Extension Source)
open Response (Point)
open Response.Refine (Chosen)
variable {J K B D v u : ℕ}


def hiddenRank (J C K B : ℕ) := 4*(K*(1+C) + B*(1+K*(1+C)+6*C))*J*2

def inputBits (b A J C D B : ℕ) :=
  A+3+(D+ScaledPair.tagCost (1+8*b) 1 C C+(4+B)+(4+C)+1)*J*2

lemma price_rank {C K B j u v J d t : ℕ} (hJ : 1 ≤ J) (hv : 1 ≤ v) (ht : 1 ≤ t)
    (hj : j ≤ C*(J*(2*v))) (hu : u ≤ K*(1+0+j*t))
    (hd : d ≤ 4*(B*(1+u+ScaledPair.sixRank j*t))) :
    d ≤ hiddenRank J C K B*v*t := by
  have hb := ScaledPair.rank_price (B:=B) (Nat.mul_pos hJ (by omega)) ht hj hu
  exact hd.trans ((Nat.mul_le_mul_left 4 ((Nat.le_add_left _ u).trans hb)).trans_eq
    (by unfold hiddenRank;ring))

lemma fit_dim {A r d v t K W : ℕ} (hv : 1 ≤ v) (ht : t ≤ v)
    (hk : K*v^2 ≤ 2^v) (hr : r ≤ 2^(A*v)) (hd : d ≤ K*v*t) (hw : A+2 ≤ W) :
    r+d ≤ 2^(W*v) := by
  have hd' : d ≤ 2^v := hd.trans ((Nat.mul_le_mul_left _ ht).trans
    (by rw [mul_assoc,← sq];exact hk))
  have h₁ : r ≤ 2^((A+1)*v) := hr.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have h₂ : d ≤ 2^((A+1)*v) := hd'.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega)))
  apply (Nat.add_le_add h₁ h₂).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by
    have hh := Nat.mul_le_mul_right v hw
    rw [add_mul] at hh
    rw [add_mul]
    omega)

#print axioms price_rank
#print axioms fit_dim

end Cyclic.Orders.Joint.MetricWord
end
