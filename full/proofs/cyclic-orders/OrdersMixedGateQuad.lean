import OrdersMixedGuideRectangle

/-! At every point of the mixed rectangle, match
the three suffix labels at its twelve corners. The resulting
suffix partition has no dependence on a word or measured axis. -/
noncomputable section
namespace Cyclic.Orders.Joint.Guide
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
open NearFour.PairProof
open NearFour.Three (Small)
variable {B : AxisFamily n Y} {s t : Slot p j}
open Cyclic.Orders.Joint.Mixed (Checks gate twin)
open Rect (Tri Box Pair Samples corners allCorners fixBox)
variable {f : ZMod p → ZMod p → ZMod p → ℝ} (D : Checks n e j b d f Y)

section
def Named (p n : ℕ) (P : ZMod p → ZMod p → Prop) :=
  ∃ t : ZMod p → Idx n, ∀ a b, t a = t b → P a b

omit [NeZero p] in
lemma Named.pair {P Q : ZMod p → ZMod p → Prop} (h : Named p n P) (h' : Named p m Q) :
    Named p (n+m) (fun a b => P a b ∧ Q a b) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  have hc : Fintype.card (Idx n × Idx m) = 2^(n+m) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hc
  refine ⟨fun x => σ (u x,v x),?_⟩
  intro a b he
  exact ⟨hu a b (Prod.mk.inj (σ.injective he)).1,hv a b (Prod.mk.inj (σ.injective he)).2⟩

lemma at_triple {z : Tri (ZMod p)} (hz : D.E z) :
    Named p (3*b) (fun y y' => gate D.E D.u D.v D.w y y' z) := by
  have hu : Named p b (fun y y' => D.E z ∧ D.u z.1 y = D.u z.1 y') :=
    ⟨D.u z.1,fun _ _ he => ⟨hz,he⟩⟩
  have hv : Named p b (fun y y' => D.v z.2.1 y = D.v z.2.1 y') :=
    ⟨D.v z.2.1,fun _ _ he => he⟩
  have hw : Named p b (fun y y' => D.w z.2.2 y = D.w z.2.2 y') :=
    ⟨D.w z.2.2,fun _ _ he => he⟩
  rw [show 3*b=b+(b+b) by omega]
  obtain ⟨a,ha⟩ := hu.pair (hv.pair hw)
  exact ⟨a,fun y y' he => ⟨hz,(ha y y' he).1.2,(ha y y' he).2⟩⟩

lemma four (σ : Tri (ZMod p) → Tri (ZMod p)) (z : Tri (ZMod p)) (w : Pair (ZMod p))
    (hz : corners (D.E ∘ σ) z w) :
    Named p (12*b) (fun y y' => corners (gate D.E D.u D.v D.w y y' ∘ σ) z w) := by
  obtain ⟨ha,hb,hc,hd⟩ := hz
  rw [show 12*b=3*b+(3*b+(3*b+3*b)) by omega]
  exact (at_triple D ha).pair ((at_triple D hb).pair ((at_triple D hc).pair (at_triple D hd)))

theorem named {z : Box (ZMod p)} (hz : allCorners D.E z) :
    Named p (36*b) (fun y y' => allCorners (gate D.E D.u D.v D.w y y') z) := by
  obtain ⟨ha,hb,hc⟩ := hz
  rw [show 36*b=12*b+(12*b+12*b) by omega]
  exact (four D id _ _ ha).pair ((four D Rect.rot.symm _ _ hb).pair (four D Rect.rot _ _ hc))

#print axioms named
end

/-! One set of offsets and one list of generators
work simultaneously with all the suffix partitions. -/
section
def Data (D : Checks n e j b d f Y) (B : AxisFamily n Y) (U : Vec m)
    (o : ZMod p) (w : Samples (ZMod p)) (a c : ZMod p) :=
  Named p (36*b) (fun y z =>
    let s := leg (twin f y z) 0 D.P D.Q D.R o w.1.2 a
    Compatible n e Y U s ∧ Usable B s ∧
    ∀ i, IBox (e+6) U (frontRow (B:=B) D o w a y i - frontRow (B:=B) D o w a z i +
      (nextRow (B:=B) D o w c y i - nextRow (B:=B) D o w c z i) +
      (lastRow (B:=B) D o w (o-a-c) y i - lastRow (B:=B) D o w (o-a-c) z i)))

structure Frozen (D : Checks n e j b d f Y) (B : AxisFamily n Y) (U : Vec m) where
  o : ZMod p
  w : Samples (ZMod p)
  E : ZMod p × ZMod p → Prop
  pop : eps n ≤ pr E
  live : ∀ a c, E (a,c) → Data D B U o w a c

theorem freeze (hn : 1 ≤ n) (hs : eps n ≤ pr (SplitEvent D.dummy B)) :
    ∃ U : Vec (d+d+d+d), Nonempty (Frozen D B U) := by
  obtain ⟨o,w,h⟩ := freeze_box hs
  obtain ⟨U,h₀,h₁,h₂,h₃⟩ := pay_four e (D.U o) (D.U (o+w.1.1))
    (D.U (o+w.2.1.1)) (D.U (o+w.2.2.1))
  refine ⟨U,⟨⟨o,w,_,h,?_⟩⟩⟩
  intro a c he
  obtain ⟨u,hu⟩ := named D he.1
  exact ⟨u,fun y z hy => rectangle D o w hn h₀ h₁ h₂ h₃ a c y z he (hu y z hy)⟩

#print axioms freeze
end

/-! The additive rectangles of the three-role event
give additive quadruples of vector rows. A single suffix tag
works for every axis in the resulting quadruple test. -/
section
open NearFour.Slope (Quad alt4)
open NearFour.Three (box_sub)
variable {D} (G : Frozen D B U)

def Frozen.domain (a : ZMod p) := ∃ c, G.E (a,c)

def table (a : ZMod p) := frontRow (B:=B) D G.o G.w a

theorem quads :
    eps (4*n) ≤ pr (fun q => Quad G.domain q ∧ Named p (144*b)
      (fun y z => ∀ i, IBox (e+8) U (alt4 (table G) q y i - alt4 (table G) q z i))) := by
  let P := fun (a u : ZMod p) => G.E (a-u,u)
  have hp : eps n ≤ pr (fun z : ZMod p × ZMod p => P z.1 z.2) := by
    rw [Cube.pr_pair_rev P]
    have h := G.pop
    rw [Ordered.pr_snd] at h
    refine h.trans_eq (Law.avg_congr _ ?_)
    exact fun u _ => (Cube.pr_shift_sub (fun a => G.E (a,u)) u).symm
  apply Return.rectangles P _ hp
  intro a c u w ha hb hc hd
  simp only [Quad,alt4,Pi.sub_apply,Pi.add_apply,show a-u+(c-w)-(c-u)=a-w by abel]
  refine ⟨⟨⟨u,ha⟩,⟨w,hd⟩,⟨u,hb⟩,⟨w,hc⟩⟩,?_⟩
  have hrow (x y) (ht : P x y) :
      Named p (36*b) (fun y₁ y₂ => ∀ i, IBox (e+6) U
        (table G (x-y) y₁ i - table G (x-y) y₂ i +
        (nextRow (B:=B) D G.o G.w y y₁ i - nextRow (B:=B) D G.o G.w y y₂ i) +
        (lastRow (B:=B) D G.o G.w (G.o-x) y₁ i - lastRow (B:=B) D G.o G.w (G.o-x) y₂ i))) := by
    obtain ⟨t,ht⟩ := G.live (x-y) y ht
    refine ⟨t,fun y₁ y₂ hy i => ?_⟩
    have hh := (ht y₁ y₂ hy).2.2 i
    rwa [show G.o-(x-y)-y=G.o-x by abel] at hh
  obtain ⟨u₀,h₀⟩ := ((hrow a u ha).pair (hrow c u hb)).pair ((hrow a w hc).pair (hrow c w hd))
  rw [show 144*b=(36*b+36*b)+(36*b+36*b) by omega]
  refine ⟨u₀,?_⟩
  intro y z h i
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h₀ y z h
  convert box_sub (box_sub (h₁ i) (h₂ i)) (box_sub (h₃ i) (h₄ i)) using 1
  abel

#print axioms quads
end

end Cyclic.Orders.Joint.Guide
end
