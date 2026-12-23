import OrdersStencilModel

/-! Subtract one retained row from every other retained
row. Equal auxiliary labels then give literal integer differences
on a single list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stencil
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

open Cyclic.Orders.NearFour.PairProof (Slot Compatible Usable Realized unaryValue Surface values)
open Formal (Valid)
open Menu (eval cost)
variable {Y : ZMod p → Vec r} {B : AxisFamily n Y} {s : Slot p j} {U : Vec d}
  {F : ZMod p → ZMod p → ℝ}


open Cyclic.Orders.NearFour.Slope (Quad alt4)
open NearFour.Exact.Spectral (boxBalls)
open Cyclic.Counting (size num)
variable (R : Surface j e B F U)

def GoodRows (k b a : ℕ) (F : ZMod p → ZMod p → ℝ) (D : ℕ)
    (S : ZMod p → Prop) (o : ZMod p) (V : Vec m) :=
  eps a ≤ pr S ∧ ∀ x, S x → ∃ u : ZMod p → Idx k,
    ∀ y z, u y = u z → IBox b V (D • ((F x y-F o y)-(F x z-F o z)))

include R in
theorem rows (hn : 1 ≤ n) (he : e ≤ n) (hl : l ≤ n^2) (hp : p ≤ 2^(l+1))
    (hB : Meet.Bounded _ B) :
    ∃ (S : ZMod p → Prop) (o : ZMod p),
    ∃ m ≤ d + (Walks.factor₀*(bits n)^2*B.m+d), ∃ V : Vec m,
      GoodRows (n+(j+j)) (max (e+1) (2*n+(Walks.side*bits n+1))) (charge n) F B.D S o V := by
  obtain ⟨S,o,ho,hμ,hS,m,hm,V,hv⟩ := differences R hn he hl hp
  refine ⟨S,o,d+m,Nat.add_le_add_left hm _,Fin.append U V,hμ,?_⟩
  intro a ha
  have hcard : Fintype.card (Idx n × Idx j × Idx j) = 2^(n+(j+j)) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hcard
  refine ⟨fun x => σ (B.tag x,(R.s a).own x,(R.s o).own x),?_⟩
  intro y z h
  obtain ⟨hb,h₀⟩ := Prod.mk.inj (σ.injective h)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h₀
  obtain ⟨hc,hs⟩ := R.eligible (hS a ha)
  obtain ⟨hd,ht⟩ := R.eligible ho
  have hh := compare hn hB hs hc ht hd (hv a ha) hb h₁ h₂
  rwa [R.f,R.f] at hh

#print axioms rows
end Cyclic.Orders.Joint.Stencil
end
