import OrdersCommonTestLaws

/-! Combine each role's tag with the common measurement
tag. The event and the padded scalar lists are independent of the
chosen component. -/
noncomputable section
namespace Cyclic.Orders.Joint.CommonTest
open Finset
open NearFour (Vec Formal)
open Cube (pr)
open Ordered (Idx)
open Sharp (eps)
open Denom.Exact (IBox)
open Menu (eval)
open Digits (Measured)
open Cyclic.Orders.Joint.Batch (Family Rows Bundle unpack family project)
open Walks (Palette)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n v l d r k e b m s K J A B C : ℕ} [NeZero p] {W : Vec d}
    {I : Type} [AddCommGroup I] [Fintype I]



variable {g : ZMod p → ZMod p → Vec v}
    (R : Pair K J B C A n e W g)
def labels (K J : ℕ) := 5200000*(1+2*K)+J

lemma names (K J n : ℕ) :
    Replicas.tagBits (Batch.budget n (K*n))+J*n = labels K J*n := by
  unfold labels Replicas.tagBits Batch.budget
  ring

set_option maxHeartbeats 3900000 in
theorem tests (hn : 2 ≤ n) :
    Nonempty (Laws (labels K J*n) (A*n) (Batch.budget n (K*n)) (out C n d v)
      (mul R.readout.q g) (Meet.lift R.readout.z)) := by
  let b := Batch.budget n (K*n)
  let T := Idx (Replicas.tagBits b) × Idx (J*n)
  have hT : Fintype.card T = 2^(labels K J*n) := by
    unfold T b
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← pow_add,names]
  let σ := Fintype.equivFinOfCardEq hT
  let t := fun (a : ZMod p → ZMod p → Idx (Replicas.tagBits b)) x y =>
    σ (a x y,R.readout.tag y)
  have htag {a x} {w : Formal (ZMod p)} (h : w.Valid (t a x)) :
      w.Valid (a x) ∧ w.Valid R.readout.tag :=
    ⟨h.mono fun _ _ he => (Prod.mk.inj (σ.injective he)).1,
     h.mono fun _ _ he => (Prod.mk.inj (σ.injective he)).2⟩
  have hsize : 700*b ≤ labels K J*n := by
    rw [← names]
    unfold Replicas.tagBits b
    omega
  choose U hU using fun v => NearFour.Three.box_pad (R.tests.size v) (R.tests.U v)
  refine ⟨⟨R.tests.E,(eps_le hsize).trans R.tests.pop,t R.tests.one,t R.tests.two,
    t R.tests.three,U,?_⟩⟩
  intro a b' c h i j k w hi hj hk li lj lk _ ei ej ek u
  obtain ⟨hi,vi⟩ := htag hi
  obtain ⟨hj,vj⟩ := htag hj
  obtain ⟨hk,vk⟩ := htag hk
  have hr := compare R.readout R.tests
    (by rw [add_mul] : A*n+J*n ≤ (A+J)*n) (by rw [add_mul,add_mul,one_mul];omega)
    (a,b',c) h i j k hi hj hk vi vj vk li lj lk
    (Meet.equal (ej.trans ei.symm)) (Meet.equal (ek.trans ei.symm)) u
  rw [effect,effect,effect,← smul_add,← smul_add]
  exact hU _ _ _ hr

#print axioms tests
end Cyclic.Orders.Joint.CommonTest
end
