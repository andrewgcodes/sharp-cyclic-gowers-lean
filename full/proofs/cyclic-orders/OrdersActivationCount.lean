import OrdersActivationPrice

/-! The bound is simultaneous over all presentations of a
fixed anchored return, including all choices of formal symbols,
generators and integral clock rows satisfying their local tests. -/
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
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (bits total)
open Cyclic.Orders.Joint.Probe (tolerance)

def constant (J K G R : ℕ) := 3*Scale.netRate J K + (2*G+17)*R

lemma difference_cost {G R : ℕ} (ht : 2 ≤ t) (hG : g ≤ G*t^b)
    (hH : H = t^b) (hR : Z.chosen.d ≤ R*t^(2*b+2)) :
    3*bits J K t b + (expense H g+2)*Z.chosen.d ≤ constant J K G R*t^(3*b+2) := by
  have hp : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  have he : expense H g + 2 ≤ (2*G+17)*t^b := by
    rw [expense,hH,add_mul,mul_assoc]
    omega
  apply (Nat.add_le_add (Nat.mul_le_mul_left 3 (Scale.net_bits J K ht b))
    (Nat.mul_le_mul he hR)).trans_eq
  rw [constant,add_mul (3*Scale.netRate J K) ((2*G+17)*R),mul_assoc 3,mul_mul_mul_comm (2*G+17),← pow_add,
    show b+(2*b+2) = 3*b+2 by omega]

theorem count_all {G R : ℕ} (ht : 2 ≤ t) (hG : g ≤ G*t^b)
    (hH : H = t^b) (hR : Z.chosen.d ≤ R*t^(2*b+2))
    (hd : d ≤ g) (hk : k ≤ g) (ha : A*t^b ≤ g)
    (hT : total J t b ≤ 2^H) (hU : Z.chosen.d ≤ 2^H) :
    ∃ T : Finset ℝ, T.card ≤ 2^(constant J K G R*t^(3*b+2)) ∧
    ∀ {I : Type} [Fintype I] (s : I → Y.Symbol) (P : ∀ i, Symbol.Input s i)
      (u : I → ℤ), cost u ≤ 2^d →
      eval (Symbol.mixedBlock P) u = 0 → eval (fun j => (s j).out) u ∈ T := by
  obtain ⟨T,hc,hs⟩ := Y.discrepancy_bound hd (expense_bound hd hk ha hT hU)
  exact ⟨T,hc.trans (Nat.pow_le_pow_right (by decide)
    (difference_cost ht hG hH hR)),fun s P u hu he => hs _ (Symbol.vanishing P u hu he)⟩

#print axioms count_all
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
