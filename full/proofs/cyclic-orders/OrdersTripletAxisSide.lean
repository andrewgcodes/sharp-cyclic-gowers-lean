import OrdersTripletChartFreeze

/-! A smaller active set only increases the available
budget. The axis entries, multiplier and all word witnesses
are preserved. -/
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
open NearFour (AxisFamily Lifts TripleTest WordSplit)
open NearFour.PairProof (SplitEvent Included Surface Slot leg)
open Rect (Box Samples fixBox)
variable {F : ZMod p → ZMod p → ℝ} {Y : ZMod p → Vec r}
    {B : AxisFamily n Y} {h : NearFour.TripleTest j l e d F Y}

section
def pad (B : AxisFamily n Y) (hn : n ≤ k) : AxisFamily k Y where
  m := B.m
  size := B.size.trans hn
  M := B.M
  pos := B.pos
  v := B.v
  D := B.D
  dpos := B.dpos
  bound := B.bound.trans (Nat.pow_le_pow_right (by decide) hn)
  s := B.s
  Z := B.Z
  lift := {
    size := B.lift.size.trans hn
    bound := fun x i => (B.lift.bound x i).trans (pow_le_pow_right₀ (by norm_num) hn)
    character := B.lift.character
    regular := by
      intro
      exact (show NearFour.Three.Small n (NearFour.defect B.Z) from B.lift.regular).mono hn
  }
  B := B.B
  tag := Batch.widen hn ∘ B.tag
  coeff := fun x y he => B.coeff x y (Batch.widen_inj hn he)

lemma pad_bound (hb : Meet.Bounded _ B) (hn : n ≤ k) : Meet.Bounded _ (pad B hn) :=
  fun i => (hb i).trans (Nat.pow_le_pow_right (by decide) hn)

lemma pad_event {z : Box (ZMod p)} (hs : SplitEvent h B z) (hn : n ≤ k) :
    SplitEvent h (pad B hn) z := by
  refine ⟨hs.1,?_⟩
  intro i a t ht
  obtain ⟨u,v,hu,hv,wu,wv,he⟩ := hs.2 i a t ht
  have hw := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  exact ⟨u,v,hu,hv,wu.trans hw,wv.trans hw,he⟩

#print axioms pad_bound
#print axioms pad_event
end

/-! Retain the actual partner functions in the
conclusion. Later comparisons at different prefixes can then
use the same triple of first indices. -/
section
open NearFour.PairProof

theorem fixed_side {F : ZMod p → ZMod p → ℝ} (h : NearFour.TripleTest j l e d F Y)
    (hn : 1 ≤ n) (hl : 4*n ≤ l)
    (v : ZMod p) (w : Samples (ZMod p)) (U : Vec (d+d+d+d))
    (h₀ : Included e (h.U v) U) (h₁ : Included e (h.U (v+w.1.1)) U)
    (h₂ : Included e (h.U (v+w.2.1.1)) U) (h₃ : Included e (h.U (v+w.2.2.1)) U)
    (hp : eps n ≤ pr (fun z : ZMod p × ZMod p => SplitEvent h B (fixBox v w z.1 z.2))) :
    ∃ R : Surface j e B F U, R.E = (fun z => SplitEvent h B (fixBox v w z.1 z.2)) ∧
      R.s = leg F h.N h.tag₁ h.tag₂ h.tag₃ v w.1.2 := by
  let s := leg F h.N h.tag₁ h.tag₂ h.tag₃ v w.1.2
  let t := leg F h.N h.tag₂ h.tag₃ h.tag₁ v w.2.1.2
  let u := leg F h.N h.tag₃ h.tag₁ h.tag₂ v w.2.2.2
  let K := fun i (k : ℕ) => (reference n Y (k • B.v i)).eval (h.N v)
  refine ⟨⟨v,s,fun _ => rfl,values B t,values B u,K,_,hp,?_⟩,rfl,rfl⟩
  intro a b hz
  let c := v-a-b
  have hab : a+b+c = v := by unfold c; abel
  have rule := lawAt h hl
  obtain ⟨⟨ha,hb,hc⟩,hparts⟩ := hz
  have hr : BaseTest n e Y U (s a) (t b) (u c) (h.N v) := by
    intro i j k x hi hj hk wi wj wk wx ei ej ek
    have hh := rule a b c ha.1 i j k x hi hj hk wi wj wk wx ei ej ek
    rw [hab] at hh
    exact h₀ _ hh
  have hA : Side e B U (s a) (t b) (u c) (h.N v) :=
    rule.side hab ha h₀ h₁ (hparts 0) rfl rfl rfl rfl
  have hB : Side e B U (t b) (u c) (s a) (h.N v) :=
    rule.next.side (show b+c+a=v by rw [← hab]; abel) hb h₀ h₂ (hparts 1) rfl rfl rfl rfl
  have hC : Side e B U (u c) (s a) (t b) (h.N v) :=
    rule.next.next.side (show c+a+b=v by rw [← hab]; abel) hc h₀ h₃ (hparts 2) rfl rfl rfl rfl
  exact ⟨hA.check,hA.usable,joint hr hn hA hB hC⟩

#print axioms fixed_side
end

end Cyclic.Orders.Joint.Triplet
end
