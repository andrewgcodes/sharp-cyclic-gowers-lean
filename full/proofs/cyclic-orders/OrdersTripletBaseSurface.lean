import OrdersTripletAxisSide

/-! Pass from a common event to prefixes with large
conditional mass. The multipliers and four total charges do not
change with this restriction. -/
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
variable {F : Board n e W f} {G : Prepared j L J H C F} {x : ZMod p}
open NearFour.PairProof (Included Surface leg Slot)
variable {V : ZMod p → Vec G.R} (P : Panel G B V)

section
def axisCost (j L J B : ℕ) := 2*charge j L J B

def Panel.dense (x : ZMod p) :=
  eps (axisCost j L J B*n) ≤ pr (fun z : ZMod p × ZMod p => P.live (x,z))

lemma active_axes (n j L J B : ℕ) : B*n ≤ axisCost j L J B*n := by
  exact Nat.mul_le_mul_right _ (by unfold axisCost charge;omega)

lemma Panel.many (hn : 2 ≤ n) : eps (axisCost j L J B*n) ≤ pr P.dense := by
  have hc : 1 ≤ charge j L J B*n := Nat.mul_pos (by unfold charge nameCost;omega) (by omega)
  have hh := Return.many (fun x (z : ZMod p × ZMod p) => P.live (x,z)) hc P.pop
  unfold Panel.dense axisCost
  rw [mul_assoc]
  exact hh

lemma Panel.large (hx : P.dense x) :
    ∃ h : good G x, (G.input x).q = P.q ∧ (P.atX x h).axis.D = P.D ∧
      eps (axisCost j L J B*n) ≤ pr (fun z : ZMod p × ZMod p =>
        SplitEvent (P.atX x h).test (pad (P.atX x h).axis (active_axes n j L J B))
          (fixBox P.o P.w z.1 z.2)) := by
  obtain ⟨u,hu⟩ := Cube.pr_exists ((eps_pos _).trans_le hx)
  obtain ⟨h,hq,hD,_⟩ := P.valid (x,u) hu
  refine ⟨h,hq,hD,hx.trans (Cube.pr_mono ?_)⟩
  intro v hv
  obtain ⟨_,_,_,hh⟩ := P.valid (x,v) hv
  exact pad_event hh _

#print axioms Panel.many
#print axioms Panel.large
end

/-! A common list contains every charged total and is
chosen before a single active prefix is inspected. At each such
prefix the returned surface retains the two actual partner rows. -/
section
def combined (a : ℕ) := a+a+a+a

def Paid (U : Vec (combined G.R)) :=
  Included n (V P.o) U ∧ Included n (V (P.o+P.w.1.1)) U ∧
  Included n (V (P.o+P.w.2.1.1)) U ∧ Included n (V (P.o+P.w.2.2.1)) U

lemma paid : ∃ U, Paid P U :=
  NearFour.PairProof.pay_four n (V P.o) (V (P.o+P.w.1.1)) (V (P.o+P.w.2.1.1)) (V (P.o+P.w.2.2.1))

structure Base (U : Vec (combined G.R)) (x : ZMod p) where
  good : Triplet.good G x
  q : (G.input x).q = P.q
  D : (P.atX x good).axis.D = P.D
  S : Surface (nameCost j L J*n) n (pad (P.atX x good).axis (active_axes n j L J B))
    (horizontal G x) U
  same : S.E = (fun z => SplitEvent (P.atX x good).test (pad (P.atX x good).axis
    (active_axes n j L J B)) (fixBox P.o P.w z.1 z.2))
  s : S.s = leg (horizontal G x) 0 (seq G.roles.one (G.input x) G.labels)
    (seq G.roles.two (G.input x) G.labels) (seq G.roles.three (G.input x) G.labels) P.o P.w.1.2

theorem base {U : Vec (combined G.R)} (hn : 2 ≤ n) (hH : 4*axisCost j L J B ≤ H)
    (hU : Paid P U) (hx : P.dense x) : Nonempty (Base P U x) := by
  obtain ⟨h,hq,hD,hμ⟩ := P.large hx
  have hl : 4*(axisCost j L J B*n) ≤ H*n := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hH
  have h₀ : 1 ≤ axisCost j L J B*n := Nat.mul_pos
    (by unfold axisCost charge nameCost;omega) (by omega)
  let R := P.atX x h
  unfold Paid at hU
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hU
  obtain ⟨S,hS,hs⟩ := fixed_side (B:=pad R.axis (active_axes n j L J B)) R.test
    h₀ hl P.o P.w U (by rw [R.common];exact h₁) (by rw [R.common];exact h₂)
    (by rw [R.common];exact h₃) (by rw [R.common];exact h₄) hμ
  rw [R.zero,R.one,R.two,R.three] at hs
  exact ⟨⟨h,hq,hD,S,hS,hs⟩⟩

#print axioms paid
#print axioms base
end

end Cyclic.Orders.Joint.Triplet
end
