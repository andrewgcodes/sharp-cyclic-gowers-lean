import OrdersTripletBaseHeight

/-! Evaluate the axis coefficients on the model
at a retained index. An input collision controls the discrepancy
without using any other prefix. -/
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

section
def Model.cell (a : ZMod p) := R.S.domain a ∧ M.coeff a = Stencil.column R.S a

def Model.val (y a : ZMod p) := eval (M.coeff a) (M.co y)

lemma eval_delta (v : Vec r) (c c' : Fin r → ℤ) :
    eval v c - eval v c' = eval v (c-c') := by
  simp only [eval,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem read_at (hn : 2 ≤ n) (ha : M.cell a)
    {y y' : ZMod p} (hy : R.axis.tag y = R.axis.tag y') (ht : (R.S.s a).own y = (R.S.s a).own y') :
    IBox n U ((P.D*P.q) • (star x G.z (f a) y - star x G.z (f a) y') -
      (M.val y a - M.val y' a)) := by
  obtain ⟨hc,hs⟩ := R.S.eligible ha.1
  obtain ⟨hw,hv⟩ := M.repr y y' hy
  have hd : P.D = R.axis.D := R.D.symm
  rw [hd] at hv
  have hh := Stencil.difference (Base.positive hn) hs hc ht hw hv
  have he (u) : (R.S.s a).F u = P.q • star x G.z (f a) u := by
    rw [R.S.f]
    change (G.input x).q • star x G.z (f a) u = _
    rw [R.q]
  rw [he,he] at hh
  unfold Model.val
  rw [eval_delta,ha.2,hd,mul_smul,smul_sub P.q]
  exact hh

#print axioms read_at
end

/-! The same local residual can be expressed by
two actual words for comparison with other prefixes. The second
word is valid at both fixed partners. -/
section
open NearFour.PairProof (Usable Realized)
variable {Y : ZMod p → Vec r} {X : AxisFamily n Y} {slot : Slot p j}

lemma realize (hs : Usable X slot) (z : Fin X.m → ℤ) (hz : ∀ i, (z i).natAbs ≤ 2^n) :
    Realized (3*n) Y slot (∑ i, z i • X.v i) (eval (Stencil.height X slot) z) := by
  choose u v hu hv h₁ h₂ he ht using Stencil.parts hs
  refine ⟨mix u z,mix v z,mix_valid z hu,mix_valid z hv,
    mix_length X.size h₁ hz,mix_length X.size h₂ hz,?_,?_⟩
  · rw [mix_eval,mix_eval]
    simp only [eval,← sum_add_distrib,← smul_add,he]
  rw [mix_eval,mix_eval]
  simp only [eval,ht,smul_sub,sum_sub_distrib]

theorem paired (ha : M.cell a) {y y' : ZMod p} (hy : R.axis.tag y = R.axis.tag y') :
    Realized (3*width j L J B n) (Meet.lift (G.input x).Z) (R.S.s a)
      (P.D • (Meet.lift (G.input x).Z y - Meet.lift (G.input x).Z y'))
      (M.val y a - M.val y' a) := by
  obtain ⟨hw,hv⟩ := M.repr y y' hy
  have h := realize (R.S.eligible ha.1).2 _ hw
  rw [hv]
  unfold Model.val
  rw [eval_delta,ha.2]
  exact h

#print axioms realize
#print axioms paired
end

/-! Every retained first index comes with the same
partner rule at every prefix. The partner triple is active and
has the prescribed frozen total. -/
section
variable (P) in
def Panel.trio (a : ZMod p) : Trio (ZMod p) :=
  (a,P.w.1.2,P.o-a-P.w.1.2)

variable (P) in
lemma Panel.sum (a : ZMod p) : total (P.trio a) = P.o := by
  simp only [Panel.trio,total]
  abel

lemma partner (ha : M.cell a) : event G.roles x G.z (P.trio a) := by
  obtain ⟨c,hc⟩ := ha.1
  rw [R.same] at hc
  have hh := hc.1.1.2.1
  rw [(P.atX x R.good).same] at hh
  change event G.roles x G.z (a,P.w.1.2,c+(P.o-a-c)-P.w.1.2) at hh
  rwa [show c+(P.o-a-c)-P.w.1.2 = P.o-a-P.w.1.2 by abel] at hh

#print axioms partner
end

end Cyclic.Orders.Joint.Triplet
end
