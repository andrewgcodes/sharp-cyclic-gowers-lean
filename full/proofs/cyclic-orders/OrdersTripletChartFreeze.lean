import OrdersTripletDataChoose

/-! The axis and the two word splits at each active
prefix keep the original three roles. All prefixes use a single
list at each total. -/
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
variable {L J H B N : ℕ}
open NearFour (TripleTest AxisFamily)
open NearFour.PairProof (SplitEvent Tags)
open Rect (Box Samples fixBox)
variable {F : Board n e W f} (G : Prepared j L J H C F) {x : ZMod p}

section
def good (x : ZMod p) := eps (nameCost j L J*n) ≤ pr (event G.roles x G.z)

def horizontal (x : ZMod p) := measuredRow f x G.z (G.input x).q

structure Point (B : ℕ) (V : ZMod p → Vec G.R) (x : ZMod p) where
  test : NearFour.TripleTest (nameCost j L J*n) (H*n) n G.R (horizontal G x) (Meet.lift (G.input x).Z)
  same : test.E = event G.roles x G.z
  zero : test.N = 0
  common : test.U = V
  one : test.tag₁ = seq G.roles.one (G.input x) G.labels
  two : test.tag₂ = seq G.roles.two (G.input x) G.labels
  three : test.tag₃ = seq G.roles.three (G.input x) G.labels
  axis : AxisFamily (B*n) (Meet.lift (G.input x).Z)
  bounded : Meet.Bounded _ axis
  pop : eps (B*n) ≤ pr (SplitEvent test axis)

theorem points (hn : 2 ≤ n) (hB : Meet.CornersAt (nameCost j L J) B) :
    ∃ V : ZMod p → Vec G.R, (∀ t, NearFour.PairProof.Included n (G.second.U t) (V t)) ∧
      ∀ x, good G x → Nonempty (Point G B V x) := by
  choose V hV using fun a => NearFour.Three.box_pad (G.second.size a) (G.second.U a)
  refine ⟨V,fun t => hV t n,?_⟩
  intro x hx
  obtain ⟨_,_,hh,hm,_⟩ := room hn G.initial 1 1 J H
  obtain ⟨Q,hE,hN,hU,h₁,h₂,h₃⟩ := local_test G.roles (G.input x) G.labels hx
    ((Nat.add_le_add_right hh 4).trans G.charge) hm
    ((Nat.add_le_add_right hh 5).trans G.price) (fun t v => hV t n v) (l:=H*n)
  have hZ := (G.input x).tuple.mono (Nat.mul_le_mul_right n (budget hn j L J).2.2.2)
  obtain ⟨X,hX,hu⟩ := hB hn le_rfl hZ Q
  exact ⟨⟨Q,hE,hN,hU,h₁,h₂,h₃,X,hX,hu⟩⟩

#print axioms points
end

/-! Freeze the two integer multipliers on the prefix
set, then fix one total, three shifts and three partners. No
first index is fixed by this change of variables. -/
section
def charge (j L J B : ℕ) := nameCost j L J+J+B+B

structure Panel (B : ℕ) (V : ZMod p → Vec G.R) where
  q : ℕ
  D : ℕ
  o : ZMod p
  w : Samples (ZMod p)
  qpos : 1 ≤ q
  dpos : 1 ≤ D
  qsmall : q ≤ 2^(J*n)
  dsmall : D ≤ 2^(B*n)
  includes : ∀ t, NearFour.PairProof.Included n (G.second.U t) (V t)
  atX : ∀ x, good G x → Point G B V x
  live : ZMod p × ZMod p × ZMod p → Prop
  pop : eps (charge j L J B*n) ≤ pr live
  valid : ∀ a, live a →
    ∃ h : good G a.1, (G.input a.1).q = q ∧ (atX a.1 h).axis.D = D ∧
      SplitEvent (atX a.1 h).test (atX a.1 h).axis (fixBox o w a.2.1 a.2.2)

theorem freeze (hn : 2 ≤ n) (hB : Meet.CornersAt (nameCost j L J) B) :
    ∃ V : ZMod p → Vec G.R, Nonempty (Panel G B V) := by
  obtain ⟨V,hi,hV⟩ := points G hn hB
  let Q := fun x h => (hV x h).some
  let num := fun x => (⟨(G.input x).q-1,by
    have := (G.input x).pos;have := (G.input x).small;omega⟩ : Idx (J*n))
  let den := fun x => if h : good G x then
    (⟨(Q x h).axis.D-1,by have := (Q x h).axis.dpos;have := (Q x h).axis.bound;omega⟩ : Idx (B*n))
    else ⟨0,by positivity⟩
  obtain ⟨a,ha⟩ := Return.pigeon (good G) num G.mass
  obtain ⟨b,hb⟩ := Return.pigeon _ den ha
  let P (x : ZMod p) (u : Box (ZMod p)) :=
    ∃ h : good G x, (G.input x).q = a.val+1 ∧ (Q x h).axis.D = b.val+1 ∧
      SplitEvent (Q x h).test (Q x h).axis u
  have hh : eps (charge j L J B*n) ≤ pr (fun z : ZMod p × Box (ZMod p) => P z.1 z.2) := by
    unfold charge
    rw [add_mul,add_mul,add_mul]
    refine Return.join _ P hb ?_
    rintro x ⟨⟨hx,ha'⟩,hb'⟩
    have h₁ : (G.input x).q-1 = a.val := congrArg Fin.val ha'
    have h₂ : (Q x hx).axis.D-1 = b.val := by
      unfold den at hb'
      rw [dif_pos hx] at hb'
      exact congrArg Fin.val hb'
    exact (Q x hx).pop.trans (Cube.pr_mono fun _ hu =>
      ⟨hx,by have := (G.input x).pos;omega,by have := (Q x hx).axis.dpos;omega,hu⟩)
  obtain ⟨o,w,hw⟩ := Rect.freeze hh
  exact ⟨V,⟨⟨a.val+1,b.val+1,o,w,by omega,by omega,a.isLt,b.isLt,hi,Q,_,hw,fun _ h => h⟩⟩⟩

#print axioms freeze
end

end Cyclic.Orders.Joint.Triplet
end
