import OrdersMixedClosureBuild

/-! Recover the integer coefficients of each input
relative to a fixed representative of its axis label. The joint
defect count uses one defect of the lift and three labels. -/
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

section
def home (B : AxisFamily n Y) (x : ZMod p) :=
  Function.invFun B.tag (B.tag x)

lemma home_tag (x : ZMod p) : B.tag (home B x) = B.tag x :=
  Function.invFun_eq (f:=B.tag) (Set.mem_range_self x)

lemma regular {z : ZMod p → Fin B.m → ℤ}
    (h : ∀ x, realZ (z x) = B.B (B.Z x - B.Z (home B x))) :
    NearFour.Regular (4*n) z := by
  let name := fun w : ZMod p × ZMod p => (B.tag w.1,B.tag w.2,B.tag (w.1+w.2))
  have hn : Three.Small (n+(n+n)) name := by
    unfold Three.Small
    apply (card_le_univ _).trans
    simp only [Fintype.card_prod,Fintype.card_fin,pow_add,le_refl]
  have hc := (show Three.Small n (NearFour.defect B.Z) from B.lift.regular).combine hn Prod.mk
  rw [show 4*n=n+(n+(n+n)) by omega]
  refine Digits.after hc (NearFour.defect z) ?_
  intro x y he
  obtain ⟨hd,ht⟩ := Prod.mk.inj he
  obtain ⟨h₁,h₂,h₃⟩ := (show B.tag x.1=B.tag y.1 ∧ B.tag x.2=B.tag y.2 ∧
      B.tag (x.1+x.2)=B.tag (y.1+y.2) from by simpa only [name, Prod.mk.injEq] using ht)
  apply Digits.inj B.m
  have hd' := congrArg B.B hd
  simp only [NearFour.defect,map_sub,map_add] at hd'
  simp only [NearFour.defect,map_sub,map_add,h,home,h₁,h₂,h₃]
  have eq (a b c d e f : Vec B.m) :
      a-b+(c-d)-(e-f) = (a+c-e)-(b+d-f) := by abel
  rw [eq,hd',← eq]

theorem coordinates (hB : Meet.Bounded _ B) :
    ∃ z : ZMod p → Fin B.m → ℤ, Digits.Tuple (4*n) z ∧
      (∀ x i, (z x i).natAbs ≤ 2^n) ∧
      ∀ x y, B.tag x = B.tag y →
        (∀ i, ((z x-z y) i).natAbs ≤ 2^n) ∧ B.D • (Y x-Y y) = ∑ i, (z x-z y) i • B.v i := by
  choose z hz hc _ using fun x => B.coeff x (home B x) (home_tag x).symm
  have h (x) : realZ (z x) = B.B (B.Z x-B.Z (home B x)) := funext (hc x)
  have hb (x i) := (hz x i).trans (hB i)
  refine ⟨z,⟨B.size.trans (by omega),fun x i => (hb x i).trans
    (Nat.pow_le_pow_right (by decide) (by omega)),regular h⟩,hb,?_⟩
  intro x y he
  obtain ⟨w,hw,hr,hd⟩ := B.coeff x y he
  have heq : z x-z y = w := by
    apply Digits.inj B.m
    have hm : home B x = home B y := by unfold home;rw [he]
    rw [map_sub,h,h,← map_sub,hm,sub_sub_sub_cancel_right]
    exact (show realZ w = _ from funext hr).symm
  rw [heq]
  exact ⟨fun i => (hw i).trans (hB i),hd⟩

#print axioms regular
#print axioms coordinates
end

/-! Choose a single pair of words from the two labels
and the measured axis alone. It can be evaluated at every suffix
input without making any further choices. -/
section
def Eligible (B : AxisFamily n Y) (P : ZMod p → Idx j)
    (Q : ZMod p → Idx j × Idx j) :=
  ∀ i, WordSplit n Y P Q (B.v i)

def pair (B : AxisFamily n Y) (P : ZMod p → Idx j)
    (Q : ZMod p → Idx j × Idx j) (i : Fin B.m) :
    Formal (ZMod p) × Formal (ZMod p) :=
  if h : WordSplit n Y P Q (B.v i) then (h.choose,h.choose_spec.choose) else (0,0)

def mark (B : AxisFamily n Y) (s : Slot p j) (i : Fin B.m) :=
  pair B s.own s.other i

def chosen (B : AxisFamily n Y) (s : Slot p j) (i : Fin B.m) :=
  (mark B s i).1.eval s.F - (mark B s i).2.eval s.J

lemma ready (hs : Usable B s) : Eligible B s.own s.other := by
  intro i
  simpa only [one_smul] using hs i 1 (B.pos i)

lemma fixed_spec (hs : Usable B s) (i : Fin B.m) :
    Realized n Y s (B.v i) (chosen B s i) := by
  have h := ready hs i
  refine ⟨(mark B s i).1,(mark B s i).2,?_⟩
  unfold chosen mark pair
  rw [dif_pos h]
  exact ⟨h.choose_spec.choose_spec.1,h.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.2.2.1,h.choose_spec.choose_spec.2.2.2.1,
    h.choose_spec.choose_spec.2.2.2.2,rfl⟩

lemma height (hn : 1 ≤ n) (hs : Usable B s) (hc : Compatible n e Y U s)
    (i : Fin B.m) :
    IBox e U (chosen B s i - Stencil.height B s i) :=
  hc.unique hn (fixed_spec hs i) (Stencil.parts hs i)

#print axioms fixed_spec
#print axioms height
end

/-! Each chosen height is a fixed linear combination
of three input rows. The compatibility comparison is used only
at an admissible difference of suffix inputs. -/
section
open Cyclic.Orders.Joint.Mixed (twin)
variable {f : ZMod p → ZMod p → ZMod p → ℝ} {P Q R : Tags p j}
    {v h a : ZMod p}

def value (f : ZMod p → ZMod p → ZMod p → ℝ) (y a x : ZMod p) := f a x y

def axis (B : AxisFamily n Y) (f : ZMod p → ZMod p → ZMod p → ℝ)
    (P Q R : Tags p j) (v h a y : ZMod p) : Vec B.m :=
  chosen B (leg (value f y) 0 P Q R v h a)

lemma twin_axis (B : AxisFamily n Y) (f : ZMod p → ZMod p → ZMod p → ℝ)
    (P Q R : Tags p j) (v h a y z : ZMod p) (i : Fin B.m) :
    chosen B (leg (twin f y z) 0 P Q R v h a) i =
      axis B f P Q R v h a y i - axis B f P Q R v h a z i := by
  have hc (t) : twin f y z t = value f y t - value f z t := rfl
  simp only [axis,chosen,mark,leg,Pi.zero_apply,sub_zero,hc,Formal.eval_add_fun,Formal.eval_sub_fun]
  abel

lemma cost (hn : 1 ≤ n) {x x' y z : ZMod p}
    (hs : Usable B (leg (twin f y z) 0 P Q R v h a))
    (hc : Compatible n e Y U (leg (twin f y z) 0 P Q R v h a))
    (ht : P a x = P a x') {w : Fin B.m → ℤ}
    (hw : ∀ i, (w i).natAbs ≤ 2^n)
    (he : B.D • (Y x-Y x') = ∑ i, w i • B.v i) :
    IBox (2*n+e+1) U
      (B.D • (twin f y z a x - twin f y z a x') -
        eval (axis B f P Q R v h a y - axis B f P Q R v h a z) w) := by
  have h₁ := Stencil.difference hn hs hc ht hw he
  have h₂ := Stencil.combine (height hn hs hc) B.size hw
  rw [Menu.eval_sub] at h₂
  have h₃ := (h₁.mono (show e ≤ 2*n+e by omega)).sub h₂
  rw [sub_sub_sub_cancel_right] at h₃
  have hh : chosen B (leg (twin f y z) 0 P Q R v h a) =
      axis B f P Q R v h a y - axis B f P Q R v h a z :=
    funext (twin_axis B f P Q R v h a y z)
  rw [hh] at h₃
  exact h₃

#print axioms twin_axis
#print axioms cost
end

end Cyclic.Orders.Joint.Guide
end
