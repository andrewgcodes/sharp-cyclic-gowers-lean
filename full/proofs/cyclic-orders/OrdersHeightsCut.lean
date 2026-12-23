import OrdersHeightsBind

/-! Take one total model of all heights on a cyclic
group and use the vector measurement once. -/
noncomputable section
namespace Cyclic.Orders.Joint.Groups
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open CommonTest (Laws)
open Batch (project)
open Cyclic.Orders.NearFour.PairProof
open Rect (fixBox Samples)
open Cube (pr_mono)
variable {v h : ℕ} {F : ZMod p → ZMod p → Vec v} {Y : ZMod p → Vec r}
  {B : AxisFamily n Y} {U : Vec d}
open Stencil (height bits)
variable (G : Series j e B F U)


def Ready (c : ℕ) :=
  ∃ (S : ZMod p → Prop) (o : ZMod p), G.domain o ∧
    eps (fee n c) ≤ pr S ∧ (∀ a, S a → G.domain a) ∧
    ∃ V : Vec (c*Count v B.m+d),
      ∀ a, S a → ∀ i, IBox (c+1) V (view G a i - view G o i)

theorem cut :
    ∃ L : ℕ, 1 ≤ L ∧
    ∀ {p n r v j d e : ℕ} [NeZero p] {Y : ZMod p → Vec r} {B : AxisFamily n Y}
        {U : Vec d} {F : ZMod p → ZMod p → Vec v} (G : Series j e B F U),
      1 ≤ n → e ≤ n → p ≤ 2^(n^2+1) → Count v B.m*d ≤ 2^(48*bits n) →
      Ready G (L*bits n) := by
  obtain ⟨L,hL,h⟩ := Relay.vector
  refine ⟨L,hL,?_⟩
  intro p n r v j d e _ Y B U F G hn he hp hd
  obtain ⟨g,hg,h₁⟩ := model G hn
  have hb : n ≤ bits n := by unfold bits;omega
  have hm : p ≤ 2^((bits n)^2+1) :=
    hp.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.pow_le_pow_left hb 2) _))
  obtain ⟨q,T,u,P,hq,_,hP⟩ := (h (by unfold bits;omega) (by unfold bits;omega) hm hd h₁).2
  exact bind G hq hg hP

#print axioms cut
end Cyclic.Orders.Joint.Groups
end
