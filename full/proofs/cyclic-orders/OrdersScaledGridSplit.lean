import OrdersScaledBothSizes
import OrdersReturnNearFourAssembly
import OrdersPartnersNearFour

/-! The simultaneous rectangle and anchor arguments
need only the three unary labels and a dense triple event.
The mixed split is on the full real chart including the
short directions. -/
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
open NearFour (StableGrid AxisFamily WordSplit)
open NearFour.PairProof (cornerAxes owner Tags Tag Joint Others)
open Rect (Box allCorners)
open NearFour.PairProof (lift_up stable_up power_mono reg_mono)
open Sharp


def ownerAt (P Q R : Tags p j) (i : Fin 3) (z : Box (ZMod p)) :=
  owner P Q R i (cornerAxes _ i z).1

def othersAt (P Q R : Tags p j) (i : Fin 3) (z : Box (ZMod p)) :=
  NearFour.PairProof.second P Q R i (cornerAxes _ i z).2

def JointEvent [NeZero p] {Y : ZMod p → Vec r} (E : Drop.Trio (ZMod p) → Prop)
    (P Q R : Tags p j) (B : AxisFamily n Y) (z : Box (ZMod p)) :=
  allCorners E z ∧ ∀ i a t, t ≤ B.M a →
    WordSplit n Y (ownerAt P Q R i z) (othersAt P Q R i z) (t • B.v a)

theorem axes (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, A ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p r j l : ℕ} [Fact (Nat.Prime p)], j ≤ A*n → l ≤ A*n →
    ∀ {Y : ZMod p → Vec r}, Lifts (A*n) Y → StableGrid (A*n) Y →
    ∀ E : Drop.Trio (ZMod p) → Prop, eps l ≤ pr E →
    ∀ P Q R : Tags p j,
      ∃ B : AxisFamily (C*n) Y, eps (C*n) ≤ pr (JointEvent E P Q R B) := by
  obtain ⟨K,hK,hk⟩ := (NearFour.three_shared NearFour.shared_aux) (64*A) (by omega)
  obtain ⟨C,hC,hc⟩ := (NearFour.anchor_bridge NearFour.anchors) K (by omega)
  refine ⟨C,by omega,?_⟩
  intro n hn p r j l _ hj hl Y hY hs E hE' P Q R
  obtain ⟨G⟩ := NearFour.ShortGrid.split_at
    (by have := Nat.le_mul_of_pos_left n hA; omega : 1 ≤ A*n) hY hs
  have ha : A*n ≤ 64*A*n := Nat.mul_le_mul_right _ (by omega)
  have hb : 16*(A*n) ≤ 64*A*n := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have hw (x i) : (G.T x i).natAbs ≤ 2^(64*A*n) := by
    have ht := G.bound x i
    rw [Int.abs_eq_natAbs] at ht
    exact le_trans (by exact_mod_cast ht : (G.T x i).natAbs ≤ 2^(16*(A*n))) (power_mono hb)
  have hE : eps (64*A*n) ≤ pr (allCorners E) := by
    have hx := (pow_le_pow_left₀ (eps_pos l).le hE' 64).trans (Rect.simultaneous E)
    rw [← eps_pow,Nat.mul_comm] at hx
    exact (eps_le (by rw [mul_assoc];omega)).trans hx
  have htag : Fintype.card (Tag j) ≤ 2^(64*A*n) :=
    (Fintype.card_fin _).le.trans (power_mono (hj.trans ha))
  have hother : Fintype.card (Joint j) ≤ 2^(64*A*n) := by
    simp only [Joint,Tag,Fintype.card_prod,Fintype.card_fin,← pow_add]
    exact power_mono (by omega)
  obtain ⟨S,E',hS,hsz,sub,hp,hw'⟩ := hk _ hn (hY.size.trans ha) G.T (reg_mono G.regular hb)
    hw htag hother _ hE (cornerAxes _) (owner P Q R) (NearFour.PairProof.second P Q R)
  have hh : 64*A*n ≤ K*n := Nat.mul_le_mul_right _ hK
  have bound (i z) : (Cube.values (ownerAt P Q R i z)).card ≤ 2^(A*n) :=
    (card_le_univ _).trans (by rw [Fintype.card_fin]; exact power_mono hj)
  obtain ⟨B,E'',hsub,hpop,hb'⟩ := hc _ hn (lift_up hY (ha.trans hh)) (ha.trans hh)
    (hb.trans hh) G S hS hsz E' hp (ownerAt P Q R) (othersAt P Q R) bound hw'
  exact ⟨B,hpop.trans (pr_mono fun z hz => ⟨sub z (hsub _ hz),fun i => hb' i z hz⟩)⟩


#print axioms axes

end Cyclic.Orders.Joint.ScaledPair
end
