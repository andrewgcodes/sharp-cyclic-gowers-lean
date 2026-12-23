import OrdersHeightsCut

/-! All coordinates of the horizontal difference
use a single pair of row labels with the common axis label. -/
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


def Good (k b a : ℕ) (F : ZMod p → ZMod p → Vec v) (D : ℕ)
    (S : ZMod p → Prop) (o : ZMod p) (V : Vec m) :=
  eps a ≤ pr S ∧ ∀ x, S x → ∃ u : ZMod p → Idx k,
    ∀ y z, u y = u z → ∀ t, IBox b V (D • ((F x y t - F o y t)-(F x z t - F o z t)))

theorem rows {c : ℕ} (hn : 1 ≤ n) (hB : Meet.Bounded _ B) (hR : Ready G c) :
    ∃ (S : ZMod p → Prop) (o : ZMod p) (V : Vec (d+(c*Count v B.m+d))),
      Good (n+(j+j)) (max (e+1) (2*n+(c+1))) (fee n c) F B.D S o V := by
  obtain ⟨S,o,ho,hμ,hS,V,hv⟩ := hR
  refine ⟨S,o,Fin.append U V,hμ,?_⟩
  intro a ha
  have hcard : Fintype.card (Idx n × Idx j × Idx j) = 2^(n+(j+j)) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hcard
  refine ⟨fun x => σ (B.tag x,G.own a x,G.own o x),?_⟩
  intro y z h t
  obtain ⟨hb,h₀⟩ := Prod.mk.inj (σ.injective h)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h₀
  let R := G.row t
  have hdom (x) (hx : G.domain x) : R.domain x := by
    obtain ⟨u,hu⟩ := hx
    exact ⟨u,by unfold R;rw [G.same];exact hu⟩
  obtain ⟨hc,hs⟩ := R.eligible (hdom a (hS a ha))
  obtain ⟨hd,ht⟩ := R.eligible (hdom o ho)
  have hh (i : Fin B.m) : IBox (c+1) V
      (height B (R.s a) i - height B (R.s o) i) := by
    simpa only [view_apply] using hv a ha (Fintype.equivFin _ (t,i))
  have h' := Stencil.compare hn hB hs hc ht hd hh hb
    (by unfold R;rw [G.tag];exact h₁) (by unfold R;rw [G.tag];exact h₂)
  rw [R.f,R.f] at h'
  exact h'

#print axioms rows
end Cyclic.Orders.Joint.Groups
end
