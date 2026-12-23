import OrdersTripletSplitActive

/-! The two actual words at one prefix, with the
second word signed as it occurs in the two partner slots.
The comparison error is tested only on the original fixed rows. -/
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
variable {V : ZMod p → Vec G.R} {P : Panel G B V}
open Stencil (mix mix_eval mix_length mix_valid)
variable {U : Vec (combined G.R)} {R : Base P U x} (M : Model R)
open NearFour.Formal (Valid)
open NearFour.Three (box_neg)
variable {y y' : ZMod p}

section
def diffInput (g : Grid p) (x z y y' : ZMod p) := star x z g y - star x z g y'

def exchange (g : Grid p) (x z : ZMod p) (u v : Formal (ZMod p)) :=
  u.eval (star x z g) - v.eval (star x z g)

def valueGap (P : Panel G B V) (x y y' : ZMod p)
    (g : Grid p) (u v : Formal (ZMod p)) :=
  exchange g x G.z u v - (P.D*P.q) • diffInput g x G.z y y'

def term (f : ZMod p → Grid p) (x z : ZMod p)
    (u v : Formal (ZMod p)) (a : Trio (ZMod p)) :=
  u.eval (star x z (f a.1)) + v.eval (star x z (f a.2.1)) + v.eval (star x z (f a.2.2))

def pointCost (j L J B n : ℕ) := 3*width j L J B n+2

structure Bill (a x y y' : ZMod p) (P : Panel G B V) (v : ℝ) where
  i : Formal (ZMod p)
  w : Formal (ZMod p)
  one : i.Valid (G.roles.one.tag a x G.z)
  two : w.Valid (G.roles.two.tag (P.trio a).2.1 x G.z)
  three : w.Valid (G.roles.three.tag (P.trio a).2.2 x G.z)
  cost₁ : i.length ≤ 2^(pointCost j L J B n+J*n)
  cost₂ : w.length ≤ 2^(pointCost j L J B n+J*n)
  active : event G.roles x G.z (P.trio a)
  eq : v = term f x G.z i w (P.trio a)
  first : ∀ t, IBox (pointCost j L J B n+1+J*n) W
    (valueGap P x y y' (f (G.first.a t)) i w)
  second : ∀ t, IBox (pointCost j L J B n+1+J*n) W
    (valueGap P x y y' (F.P (G.first.c t)) i w)
end

/-! Subtract the common multiple of an edge from
the sum of the two words. Its measured integer tuple vanishes,
so the fixed row evaluations lie in the original box. -/
section
open NearFour.Formal (edge)
variable {u v : Formal (ZMod p)}

lemma point_length (P : Panel G B V)
    (hu : u.length ≤ 2^(3*width j L J B n)) (hv : v.length ≤ 2^(3*width j L J B n)) :
    (u+v-P.D • edge y y').length ≤ 2^pointCost j L J B n := by
  apply (Formal.length_sub ..).trans
  rw [Formal.length_nsmul,Formal.length_edge,mul_one]
  have hd := P.dsmall.trans (Nat.pow_le_pow_right (by decide)
    ((active_axes n j L J B).trans (show width j L J B n ≤ 3*width j L J B n by omega)))
  have h := Formal.length_add u v
  unfold pointCost
  rw [pow_add]
  omega

lemma point_zero {D : ℕ} {Z : ZMod p → Fin r → ℤ}
    (he : u.eval (Meet.lift Z)+v.eval (Meet.lift Z) =
      D • (Meet.lift Z y - Meet.lift Z y')) :
    (u+v-D • edge y y').eval Z = 0 := by
  have hh : (u+v-D • edge y y').eval (Meet.lift Z) = (0 : Formal (ZMod p)).eval (Meet.lift Z) := by
    rw [Formal.eval_sub,Formal.eval_nsmul,Formal.eval_edge,Formal.eval_add,he,sub_self,Formal.eval_zero]
  exact (Meet.equal hh).trans (Formal.eval_zero _)

lemma gap_eq (P : Panel G B V) (g : Grid p) (x y y' : ZMod p)
    (u v : Formal (ZMod p)) :
    valueGap P x y y' g (P.q • u) (-(P.q • v)) =
      P.q • (u+v-P.D • edge y y').eval (star x G.z g) := by
  simp only [valueGap,exchange,diffInput,Formal.eval_sub,Formal.eval_add,Formal.eval_nsmul,
    Formal.eval_edge,Formal.eval_neg,sub_neg_eq_add,smul_sub,smul_add,← mul_smul,
    Nat.mul_comm P.q P.D]

#print axioms point_zero
#print axioms gap_eq
end

/-! The active triple yields the two signed words
with the prescribed costs. Their second payment uses the same
word in the two partner positions. -/
section
lemma scaled_eval (q : ℕ) (w : Formal (ZMod p)) (g : ZMod p → ℝ) :
    w.eval (q • g) = q • w.eval g :=
  Formal.eval_map w (AddMonoidHom.mk' (fun y : ℝ => q • y) (fun y y' => smul_add _ y y')) g

set_option maxHeartbeats 3000000 in
theorem bill (ha : M.cell a) (hy : R.axis.tag y = R.axis.tag y')
    (hv : (G.input x).tag y = (G.input x).tag y') :
    Nonempty (Bill a x y y' P (M.val y a - M.val y' a)) := by
  have h := paired M ha hy
  rw [R.s] at h
  obtain ⟨u,v,hu,hv',h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨h₅,h₆⟩ := separate G.roles.one (G.input x) (hb:=G.labels) hu
  obtain ⟨h₇,h₈⟩ := separate G.roles.two (G.input x) (hb:=G.labels) (a:=(P.trio a).2.1)
    (hv'.mono (fun _ _ he => (Prod.mk.inj he).1))
  obtain ⟨h₉,_⟩ := separate G.roles.three (G.input x) (hb:=G.labels) (a:=(P.trio a).2.2)
    (hv'.mono (fun _ _ he => (Prod.mk.inj he).2))
  have h₀ := (G.input x).read _ ((h₆.add h₈).sub ((Formal.valid_edge hv).nsmul P.D))
    (point_zero h₃) _ (point_length P h₁ h₂)
  have short {w : Formal (ZMod p)} (hw : w.length ≤ 2^(3*width j L J B n)) :
      (P.q • w).length ≤ 2^(pointCost j L J B n+J*n) := by
    rw [← R.q]
    exact (G.input x).short (hw.trans (Nat.pow_le_pow_right (by decide) (by unfold pointCost;omega)))
  rw [R.q] at h₅ h₇ h₉ h₀
  refine ⟨⟨P.q • u,-(P.q • v),h₅,h₇.neg,h₉.neg,short h₁,by rw [Formal.length_neg];exact short h₂,
    partner M ha,?_,fun t => by rw [gap_eq];exact (h₀ t).1,fun t => by rw [gap_eq];exact (h₀ t).2⟩⟩
  rw [h₄]
  simp only [term,leg,horizontal,measuredRow,R.q,Panel.trio,Pi.zero_apply,sub_zero,Formal.eval_add_fun,
    scaled_eval,Formal.eval_nsmul,Formal.eval_neg]
  abel

#print axioms bill
end

end Cyclic.Orders.Joint.Triplet
end
