import OrdersStencilEnergy

/-! Extend the simultaneous relation with exact agreement.
The auxiliary size used by the vector packing argument absorbs the
constant radius of this extension. -/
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

def bits (n : ℕ) := 600*(4*n)

theorem model (hn : 1 ≤ n) :
    ∃ g : ZMod p → Vec B.m,
      eps (6*(4*n)) ≤ pr (fun a => R.domain a ∧ g a = column R a) ∧
      Walks.Palette (bits n) (boxes B.m (e+7) U) g := by
  obtain ⟨g,_,hp,P,hP⟩ := Ordered.Graph.model _ _ _ (show 1 ≤ 4*n by omega) (energy R)
  refine ⟨g,hp,fun i => g (P i).1+g (P i).2-g ((P i).1+(P i).2),?_⟩
  intro a b
  obtain ⟨i,hi⟩ := hP a b
  exact ⟨i,(boxes B.m (e+7) U).mono (show 416 ≤ bits n by unfold bits;omega) hi⟩

def charge (n : ℕ) := 6*(4*n) + (10001*bits n+1+bits n+bits n)

theorem differences (hn : 1 ≤ n) (he : e ≤ n) (hl : l ≤ n^2)
    (hp : p ≤ 2^(l+1)) :
    ∃ (S : ZMod p → Prop) (a₀ : ZMod p), R.domain a₀ ∧
      eps (charge n) ≤ pr S ∧ (∀ a, S a → R.domain a) ∧
      ∃ m ≤ Walks.factor₀*(bits n)^2*B.m+d, ∃ V : Vec m,
        ∀ a, S a → ∀ i, IBox (Walks.side*bits n+1) V (column R a i - column R a₀ i) := by
  obtain ⟨g,hg,hh⟩ := model R hn
  have ht : n ≤ bits n := by unfold bits;omega
  have hH : Fintype.card (ZMod p) ≤ 2^(l+1) := by rwa [ZMod.card]
  obtain ⟨T,i,m,hm,V,hV⟩ := vector (hn.trans ht) (by unfold bits;omega)
    (hl.trans (Nat.pow_le_pow_left ht _)) hH hh
  obtain ⟨v,hv⟩ := Return.pigeon _ i hg
  obtain ⟨a₀,⟨h₀,h₁⟩,h₂⟩ := Cube.pr_exists ((eps_pos _).trans_le hv)
  refine ⟨_,a₀,h₀,hv,fun _ h => h.1.1,m,hm,V,?_⟩
  intro a ha j
  have h := (hV a j).sub (hV a₀ j)
  simp only [Pi.sub_apply,ha.2,h₂,h₁,ha.1.2,sub_sub_sub_cancel_right] at h
  exact h

#print axioms model
#print axioms differences
end Cyclic.Orders.Joint.Stencil
end
