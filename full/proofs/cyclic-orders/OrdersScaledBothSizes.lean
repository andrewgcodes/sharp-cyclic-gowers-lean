import OrdersScaledBothWord

/-! The retained row and tag costs grow linearly
in the input bit scale. The two progressions together have
rank bounded by a constant times the scale times t. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}
open Response (Point)
open Response.Refine (Chosen)
variable {C K A t v J B : ℕ}


lemma event_price (b : ℕ) (hs : s ≤ C*n) :
    eventCost b n s ≤ eventCost b 1 C * n := by
  unfold eventCost
  calc _ ≤ (2*b+3)*(C*n+(C*n+C*n)+(n+n)) + (n+(n+n))*b := by gcongr
       _ = _ := by ring

lemma tag_price (b : ℕ) (hj : j ≤ C*n) (hs : s ≤ C*n) :
    tagCost b n j s ≤ tagCost b 1 C C*n := by
  unfold tagCost sharedTag paidTag
  calc _ ≤ C*n + ((C*n+n)+(C*n+(C*n+n)+(C*n+(C*n+n)+
         (C*n+(C*n+n)+((n+n)+(n+n))))))*b := by gcongr
       _ = _ := by ring

lemma rank_price {u : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (hj : j ≤ C*n)
    (hu : u ≤ K*(1+0+j*t)) :
    u + B*(1+u+sixRank j*t) ≤
      (K*(1+C) + B*(1+K*(1+C)+6*C))*n*t := by
  have hp : 1 ≤ n*t := Nat.mul_pos hn ht
  have hd : j*t ≤ C*n*t := Nat.mul_le_mul_right _ hj
  have he : u ≤ K*((n*t)+C*n*t) := hu.trans (Nat.mul_le_mul_left _ (by omega))
  have hh : sixRank j*t ≤ 6*(C*n*t) := by
    unfold sixRank
    simp only [Nat.add_mul]
    omega
  calc _ ≤ K*((n*t)+C*n*t) + B*(n*t+K*((n*t)+C*n*t)+6*(C*n*t)) :=
          Nat.add_le_add he (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hp he) hh))
       _ = _ := by ring

#print axioms event_price
#print axioms tag_price
#print axioms rank_price

end Cyclic.Orders.Joint.ScaledPair
end
