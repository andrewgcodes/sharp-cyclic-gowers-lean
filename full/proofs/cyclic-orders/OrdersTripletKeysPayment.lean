import OrdersTripletReadGroup

/-! One prefix label and one horizontal partition
per prefix are attached to each role and first index. They can
be used on an entire list of prefixes simultaneously. -/
noncomputable section
namespace Cyclic.Orders.Joint.Triplet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx Row slice D)
open Coefficients (chain tag)
open NearFour (Vec Formal)
open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (IBox)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n e d r j b l k s m : ℕ} [NeZero p] {W : Vec d} {U : Vec r}
open Tests (Ask Value)
open Menu (eval cost)
variable {f : ZMod p → Grid p} {a z : ZMod p} {t u : ℕ}
open Drop (Trio total)
open Tests (First Second Match Good)
variable {A C g : ℕ}

section
variable (F : Board n e W f) (R : Private s r f)
    {D : First j g n 0 W R.V F.key (fun _ => True)} (T : Second D A C)

structure Role (h : ZMod p × ZMod p → ZMod p) where
  start : ZMod p → ZMod p → Idx ((s+n)*Tests.asks j)
  label : ZMod p → ZMod p → ZMod p → Idx ((s+n)*Tests.asks j)
  good : ∀ (a z : ZMod p) {u k l : ℕ} (x : Fin u → ZMod p) (w : Fin u → Formal (ZMod p)),
    u ≤ 2^k → (∀ i, (w i).length ≤ 2^l) → (∀ i, start a (x i) = start a z) →
    (∀ i, (w i).Valid (label a (x i))) → (∀ i, (w i).Valid (label a z)) →
    Good F.key R.V W (price s k l) (sample F z x w) (Tests.needs T a h)

theorem role (he : n+e ≤ s) (h : ZMod p × ZMod p → ZMod p) :
    Nonempty (Role F R T h) := by
  choose i t hv using fun a => group F R (Tests.bounded T a h) he
  exact ⟨⟨i,t,fun a z _ _ _ x w => hv a (z:=z) x w⟩⟩

#print axioms role
end

/-! Use one set of three roles for all labels. The
three estimates at any prefix must use exactly those partitions
when compared across distinct prefixes. -/
section
variable (F : Board n e W f) (R : Private s r f)
    {D : First j g n 0 W R.V F.key (fun _ => True)} (T : Second D A C)

structure SetUp where
  one : Role F R T Prod.fst
  two : Role F R T Prod.snd
  three : Role F R T (fun u => -(u.1+u.2))

theorem setup (he : n+e ≤ s) : Nonempty (SetUp F R T) :=
  ⟨⟨(role F R T he _).some,(role F R T he _).some,(role F R T he _).some⟩⟩

variable {F R T}
def SetUp.active (M : SetUp F R T) (a : Trio (ZMod p)) (i z : ZMod p) :=
  M.one.start a.1 i = M.one.start a.1 z ∧
  M.two.start a.2.1 i = M.two.start a.2.1 z ∧
  M.three.start a.2.2 i = M.three.start a.2.2 z

def Role.tag {h : ZMod p × ZMod p → ZMod p} (M : Role F R T h) (a x z y : ZMod p) :=
  (M.label a x y,M.label a z y)

#print axioms setup
end

/-! The common-total estimate for lists of prefixes.
The agreement hypothesis uses only the initial scalar progression
and the original stack, with no contribution from earlier tests. -/
section
variable (F : Board n e W f) (R : Private s r f)
    {D : First j g n 0 W R.V F.key (fun _ => True)} (T : Second D A C)

variable {F R T}

lemma Role.read {h : ZMod p × ZMod p → ZMod p} (M : Role F R T h)
    {x : Fin u → ZMod p} {w : Fin u → Formal (ZMod p)}
    (hu : u ≤ 2^k) (hw : ∀ i, (w i).length ≤ 2^l)
    (ha : ∀ i, M.start a (x i) = M.start a z)
    (hv : ∀ i, (w i).Valid (M.tag a (x i) z)) :
    Good F.key R.V W (price s k l) (sample F z x w) (Tests.needs T a h) :=
  M.good a z x w hu hw ha (fun i => (hv i).mono fun _ _ h => (Prod.mk.inj h).1)
    (fun i => (hv i).mono fun _ _ h => (Prod.mk.inj h).2)

set_option maxHeartbeats 3000000 in
theorem SetUp.pay (M : SetUp F R T)
    (hg : price s k l+4 ≤ g) (hn : n ≤ price s k l) (hA : price s k l+5 ≤ A)
    {a : Trio (ZMod p)} (ha : T.E a) {x : Fin u → ZMod p}
    {i j' v : Fin u → Formal (ZMod p)} (hu : u ≤ 2^k)
    (hc : ∀ t, M.active a (x t) z)
    (hi : ∀ t, (i t).Valid (M.one.tag a.1 (x t) z))
    (hj : ∀ t, (j' t).Valid (M.two.tag a.2.1 (x t) z))
    (hv : ∀ t, (v t).Valid (M.three.tag a.2.2 (x t) z))
    (wi : ∀ t, (i t).length ≤ 2^l) (wj : ∀ t, (j' t).length ≤ 2^l)
    (wv : ∀ t, (v t).length ≤ 2^l)
    (ej : Match D (price s k l+1) (sample F z x j' - sample F z x i))
    (ev : Match D (price s k l+1) (sample F z x v - sample F z x i)) :
    IBox n (T.U (total a))
      (observe z x i (f a.1) + observe z x j' (f a.2.1) + observe z x v (f a.2.2)) :=
  Tests.conclude T ha hg hn hA
    (M.one.read hu wi (fun t => (hc t).1) hi)
    (M.two.read hu wj (fun t => (hc t).2.1) hj)
    (M.three.read hu wv (fun t => (hc t).2.2) hv) ej ev

#print axioms SetUp.pay
end

end Cyclic.Orders.Joint.Triplet
end
