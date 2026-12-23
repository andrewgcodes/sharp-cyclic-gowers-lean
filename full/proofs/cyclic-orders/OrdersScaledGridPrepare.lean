import OrdersScaledGridSplit

/-! Apply the short-lattice split to the actual second
test. Only its density, tags and stable clock enter the
coefficient budget. -/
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


variable {S : ZMod p → Prop} {q h h' L N B H J O : ℕ}
variable [Fact (Nat.Prime p)] {P : Selection π F S q h h' l a c N B}

def Working (T : Second π F P m j L O H J) (U : AxisFamily n P.Y) :=
  JointEvent T.X T.i T.j T.k U

theorem prepare (A : ℕ) (ha : 1 ≤ A) :
    ∃ D : ℕ, A ≤ D ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [AddCommGroup G]
      {r q h h' l a c N B m j L O H J : ℕ}
      {S : ZMod p → Prop} {π : Vec r →+ G} {F : ZMod p → ZMod p → G}
      {P : Selection π F S q h h' l a c N B} (T : Second π F P m j L O H J),
      j ≤ A*n → m ≤ A*n → c ≤ A*n →
      ∃ U : AxisFamily (D*n) P.Y, eps (D*n) ≤ pr (Working T U) := by
  obtain ⟨D,hD,hs⟩ := axes A ha
  refine ⟨D,hD,?_⟩
  intro n hn p _ G _ r q h h' l a c N B m j L O H J S π F P T hj hm hc
  exact hs n hn hj hm (lift_up P.lifts hc) (stable_up P.stable hc) T.X T.pop T.i T.j T.k

#print axioms prepare

end Cyclic.Orders.Joint.ScaledPair
end
