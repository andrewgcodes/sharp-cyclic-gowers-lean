import OrdersMixedConcatNames

/-! The three suffix partitions condition the word
test. A common event and a fixed list at each total work for all
suffixes before any additional restrictions on the words. -/
noncomputable section
namespace Cyclic.Orders.Joint.Mixed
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

open Ordered (D Row)
open Stencil (boxes)
open Menu (eval)
variable {Y : ZMod p → Vec r} {W : Vec d} {U : Vec m}
open Walks (Palette)
open Digits (Tuple)
open Tests (Ask TrueAt Value)
open NearFour (Formal)
open NearFour.PairProof (Tags LawAt)
open Drop (Trio)
variable {s t A B C : ℕ} {f : ZMod p → ZMod p → ZMod p → ℝ}

section
def gate (E : Trio (ZMod p) → Prop) (u v w : Tags p b) (y z : ZMod p)
    (x : Trio (ZMod p)) :=
  E x ∧ u x.1 y = u x.1 z ∧ v x.2.1 y = v x.2.1 z ∧ w x.2.2 y = w x.2.2 z

def twin (f : ZMod p → ZMod p → ZMod p → ℝ) (y z a x : ZMod p) := f a x y - f a x z

structure Checks (l e j b d : ℕ) (f : ZMod p → ZMod p → ZMod p → ℝ)
    (Y : ZMod p → Vec r) where
  E : Trio (ZMod p) → Prop
  pop : eps j ≤ pr E
  P : Tags p j
  Q : Tags p j
  R : Tags p j
  u : Tags p b
  v : Tags p b
  w : Tags p b
  U : ZMod p → Vec d
  test : ∀ y z, LawAt l e (twin f y z) 0 U Y P Q R (gate E u v w y z)

def Checks.dummy (D : Checks l e j b d f Y) :
    NearFour.TripleTest j (4*l) e d 0 Y where
  E := D.E
  pop := D.pop
  tag₁ := D.P
  tag₂ := D.Q
  tag₃ := D.R
  N := 0
  U := D.U
  test := by
    intro a b c h i j k w _ _ _ _ _ _ _ _ _ _
    simpa [Formal.eval] using IBox.zero (D.U (a+b+c)) e

def scale (q : ℕ) (f : ZMod p → ZMod p → ZMod p → ℝ) (a x y : ZMod p) :=
  q • f a x y

omit [NeZero p] in
lemma twin_scale (q : ℕ) (y z a : ZMod p) : twin (scale q f) y z a = diff q y z (f a) := by
  funext x
  simp only [twin,scale,diff,smul_sub]

#print axioms twin_scale
end

/-! All three roles see the same measured values.
The word and suffix conditions are applied only to their bounded
unary requests. -/
section
variable (F : Family n e W f) (R : Private n s W f)
  {D : Tests.First j k n s W R.V F.key R.S} (T : Tests.Second D A C)

def widen (h : n ≤ j) (u : Tags p n) : Tags p j :=
  fun x => Batch.widen h ∘ u x

omit [NeZero p] in
lemma valid_widen {h : n ≤ j} {u : Tags p n} {x : ZMod p} {i : Formal (ZMod p)}
    (hi : i.Valid (widen h u x)) : i.Valid (u x) :=
  hi.mono fun _ _ hh => Batch.widen_inj h hh

include T in
set_option maxHeartbeats 4200000 in
theorem apply_tests (he : e ≤ n) (hl : Tests.loss j n s ≤ b)
    (hj : n*Tests.asks j ≤ b) (hk : price n s (4*l)+4 ≤ k)
    (hA : price n s (4*l)+5 ≤ A) :
    ∃ (d : ℕ) (Z : ZMod p → Fin d → ℤ), Tuple (j*n+j*n) Z ∧
      Nonempty (Checks l n b ((s+n)*Tests.asks j) C (scale R.q f) (Meet.lift Z)) := by
  obtain ⟨r,Z,hZ,h⟩ := measurement F D
  obtain ⟨P,u,h₁⟩ := names F R T he Prod.fst
  obtain ⟨Q,v,h₂⟩ := names F R T he Prod.snd
  obtain ⟨J,w,h₃⟩ := names F R T he (fun h => -(h.1+h.2))
  choose U hU using fun a => NearFour.Three.box_pad (T.size a) (T.U a)
  refine ⟨r,Z,hZ,⟨⟨T.E,(eps_le hl).trans T.pop,widen hj P,widen hj Q,widen hj J,u,v,w,U,?_⟩⟩⟩
  intro y z a b c hx i j k t hi hj hk' wi wj wk _ ei ej ek
  obtain ⟨hE,hP,hQ,hJ⟩ := hx
  have hh := Tests.conclude T hE hk (by unfold price;omega) hA
    (h₁ a y z hP i (valid_widen hi) _ wi)
    (h₂ b y z hQ j (valid_widen hj) _ wj)
    (h₃ c y z hJ k (valid_widen hk') _ wk)
    (h j i (ej.trans ei.symm) _ _ _ _) (h k i (ek.trans ei.symm) _ _ _ _)
  rw [twin_scale,twin_scale,twin_scale,
    show t.eval ((0 : ZMod p → ZMod p → ℝ) (a+b+c)) = 0 by simp [Formal.eval],sub_zero]
  exact hU _ _ _ hh

#print axioms apply_tests
end

end Cyclic.Orders.Joint.Mixed
end
