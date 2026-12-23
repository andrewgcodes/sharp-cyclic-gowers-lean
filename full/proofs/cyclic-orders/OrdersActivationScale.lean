import OrdersChoiceAlphabet

/-! Integer costs in the kernel test. The rank of the source
presentation is linear in the hidden width, and its polynomial
side bound is uniform over all actual letters. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}

theorem entries_cost {R q : ℕ} (hR : R ≤ 2^H)
    (z : Fin R → ℤ) (hz : ∀ i, (z i).natAbs ≤ 2^q)
    (c : ℕ) (hc : c ≤ 2^(2*H)) (hq : H+H+q+1 ≤ A*t^b) :
    2^H * cost z + c ≤ 2^(A*t^b) := by
  have h : cost z ≤ R*2^q := by
    apply (sum_le_sum (s:=univ) (fun i _ => hz i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact length_budget hR h hq hc

lemma rank_small (W C b : ℕ) (hb : 1 ≤ b) :
    ∃ N : ℕ, ∀ t ≥ N, (W+2*C+7)*C*t^(b+1) ≤ 2^(t^b) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (NearFour.Extract.eventually_small ((W+2*C+7)*C) (b+1))
  exact ⟨N,fun t ht => (hN t ht).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (Nat.ne_of_gt hb) t))⟩

#print axioms entries_cost
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
