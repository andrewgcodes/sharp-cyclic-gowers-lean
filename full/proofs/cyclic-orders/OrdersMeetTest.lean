import OrdersMeetReal

/-! The common tuple turns the three-word estimate
into a test with zero reference function. The output width at a
total is padded without introducing additional active columns. -/
noncomputable section
namespace Cyclic.Orders.Joint.Meet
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



variable {B C J A : ℕ} {W : Vec d} {F : Ordered.Row 2 (ZMod p) ℝ}
  (R : Digits.Pair B C J A n e W F)

def tagCost (J : ℕ) := 5200000+J

def scaled (a : ZMod p) : ZMod p → ℝ :=
  fun x => R.readout.q • Stack.uncurryRow F a x

lemma scale_eval (a : ZMod p) (w : Formal (ZMod p)) :
    w.eval (scaled R a) = R.readout.q • w.eval (Stack.uncurryRow F a) := by
  let L : ℝ →+ ℝ := AddMonoidHom.mk' (fun x => R.readout.q • x)
    (fun x y => smul_add _ x y)
  exact Formal.eval_map w L (Stack.uncurryRow F a)

theorem test (hn : 2 ≤ n) :
    Nonempty (NearFour.TripleTest (tagCost J*n) (A*n) n (C*n^3) (scaled R) (lift R.readout.z)) := by
  let K := Idx (Replicas.tagBits n) × Idx (J*n)
  have hK : Fintype.card K = 2^(tagCost J*n) := by
    unfold K tagCost Replicas.tagBits
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,add_mul,pow_add]
  let σ := Fintype.equivFinOfCardEq hK
  let t := fun (a : ZMod p → ZMod p → Idx (Replicas.tagBits n)) x y =>
    σ (a x y,R.readout.tag y)
  have htag {a x} {w : Formal (ZMod p)} (h : w.Valid (t a x)) :
      w.Valid (a x) ∧ w.Valid R.readout.tag :=
    ⟨h.mono fun _ _ he => (Prod.mk.inj (σ.injective he)).1,
     h.mono fun _ _ he => (Prod.mk.inj (σ.injective he)).2⟩
  choose U hU using fun v => Three.box_pad (R.tests.size v) (R.tests.U v)
  refine ⟨⟨R.tests.E,(eps_le (Nat.mul_le_mul_right n
    (show 700 ≤ tagCost J by unfold tagCost;omega))).trans R.tests.pop,
    t R.tests.one,t R.tests.two,t R.tests.three,fun _ _ => 0,U,?_⟩⟩
  intro a b c h i j k w hi hj hk li lj lk _ ei ej ek
  obtain ⟨hi,vi⟩ := htag hi
  obtain ⟨hj,vj⟩ := htag hj
  obtain ⟨hk,vk⟩ := htag hk
  have hr := R.compare hn (a,b,c) h i j k hi hj hk vi vj vk li lj lk
    (equal (ej.trans ei.symm)) (equal (ek.trans ei.symm))
  have hz : w.eval (fun _ => (0:ℝ)) = 0 := by simp [Formal.eval]
  rw [hz,sub_zero,scale_eval,scale_eval,scale_eval,← smul_add,← smul_add]
  exact hU _ _ _ hr

#print axioms test
end Cyclic.Orders.Joint.Meet
end
