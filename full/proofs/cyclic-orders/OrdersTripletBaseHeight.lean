import OrdersTripletBaseSurface

/-! Choose the integer coordinates and suffix model
before picking any active first label. The word identity and
agreement hold jointly over the axes. -/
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
open Digits (Tuple)
open Walks (Palette)
variable {P} {U : Vec (combined G.R)}
variable (R : Base P U x)

abbrev width (j L J B n : ℕ) := axisCost j L J B*n

abbrev Base.axis := pad (P.atX x R.good).axis (active_axes n j L J B)

structure Model where
  co : ZMod p → Fin R.axis.m → ℤ
  tuple : Tuple (4*width j L J B n) co
  bound : ∀ y i, (co y i).natAbs ≤ 2^width j L J B n
  repr : ∀ y z, R.axis.tag y = R.axis.tag z →
    (∀ i, ((co y - co z) i).natAbs ≤ 2^width j L J B n) ∧
    P.D • (Meet.lift (G.input x).Z y - Meet.lift (G.input x).Z z) =
      ∑ i, (co y-co z) i • R.axis.v i
  coeff : ZMod p → Vec R.axis.m
  reg : Palette (Stencil.bits (width j L J B n)) (boxes R.axis.m (n+7) U) coeff
  retained : eps (6*(4*width j L J B n)) ≤
    pr (fun a => R.S.domain a ∧ coeff a = Stencil.column R.S a)

lemma Base.positive (hn : 2 ≤ n) : 1 ≤ width j L J B n :=
  Nat.mul_pos (by unfold axisCost charge nameCost;omega) (by omega)

theorem model (hn : 2 ≤ n) : Nonempty (Model R) := by
  have hb : Meet.Bounded _ R.axis := pad_bound (P.atX x R.good).bounded _
  obtain ⟨z,hz,hb,hc⟩ := Guide.coordinates hb
  obtain ⟨g,hg,hr⟩ := Stencil.model R.S (Base.positive hn)
  refine ⟨⟨z,hz,hb,?_,g,hr,hg⟩⟩
  intro y y' he
  have hd : P.D = R.axis.D := R.D.symm
  rw [hd]
  exact hc y y' he

#print axioms model
end

end Cyclic.Orders.Joint.Triplet
end
