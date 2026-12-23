import OrdersMetricExtendRead
import OrdersReturnNearFourTest
import OrdersScaleMeasured

/-! Cancel the mixed terms of each rectangle.
This gives one event of quadruples of first coordinates
covering every axis and its entire integer interval. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open NearFour.Metric (Close)
open NearFour.Slope (Quad alt4)
variable [NeZero p] {Y : ZMod p → Vec r} {B : AxisFamily n Y}
  {F : ZMod p → ZMod p → G} {U : Control G} {T : ZMod p → Prop}

section
def Surface.domain (R : Surface j e B F U T) (a : ZMod p) := ∃ b, R.E (a,b)

lemma Surface.eligible (R : Surface j e B F U T) {a} (ha : R.domain a) :
    Compatible n e Y U (R.s a) ∧ Usable B (R.s a) := by
  obtain ⟨b,hb⟩ := ha
  exact ⟨(R.live _ _ hb).1,(R.live _ _ hb).2.1⟩

lemma Surface.quads (R : Surface j e B F U T) :
    eps (4*n) ≤ pr (fun q => NearFour.Slope.Quad R.domain q ∧
      ∀ i k, k ≤ B.M i → Small (e+7) U (NearFour.Slope.alt4 (values B R.s) q i k)) := by
  let P := fun (a u : ZMod p) => R.E (a-u,u)
  have hp : eps n ≤ pr (fun z : ZMod p × ZMod p => P z.1 z.2) := by
    rw [Cube.pr_pair_rev P]
    have h := R.pop
    rw [Ordered.pr_snd] at h
    refine h.trans_eq (Law.avg_congr _ ?_)
    exact fun u _ => (Cube.pr_shift_sub (fun a => R.E (a,u)) u).symm
  apply Return.rectangles P _ hp
  intro a b u v ha hb hc hd
  simp only [NearFour.Slope.Quad,NearFour.Slope.alt4,Pi.sub_apply,Pi.add_apply,show a-u+(b-v)-(b-u)=a-v by abel]
  refine ⟨⟨⟨u,ha⟩,⟨v,hd⟩,⟨u,hb⟩,⟨v,hc⟩⟩,?_⟩
  intro i k hk
  have hrow (t w) (ht : P t w) :
      Small (e+5) U (values B R.s (t-w) i k + R.g w i k + R.h (R.v-t) i k - R.w i k) := by
    have hh := (R.live (t-w) w ht).2.2 i k hk
    rwa [show R.v-(t-w)-w = R.v-t by abel] at hh
  have h := box_sub (box_sub (hrow a u ha) (hrow b u hb)) (box_sub (hrow a v hc) (hrow b v hd))
  convert h using 1
  abel


theorem Surface.rows (R : Surface j e B F U T) {x : ZMod p} (hx : R.domain x) : T x :=
  R.keep _ _ hx.choose_spec

#print axioms Surface.quads
#print axioms Surface.rows
end

/-! Interpolate a single unary function on its entire
interval in the group with the short periods removed.
The permitted interval length does not enter the error. -/
section
variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup K]
  {ρ : E →+ K} {R L₀ : ℝ} {f : G →+ K}

def Carries (f : G →+ K) (ρ : E →+ K) (U : Control G) (e : ℕ) (R : ℝ) :=
  ∀ x, Small e U x → Close ρ R (f x)

theorem Surface.slopes (X : Surface j e B F U T) (hn : 1 ≤ n)
    (h : Rectify.Long ρ L₀) (hL : 8*R ≤ L₀) (hf : Carries f ρ U (e+7) R) :
    ∃ A : ZMod p → Fin B.m → K, ∀ x, X.domain x → ∀ i t, t ≤ B.M i →
      Close ρ (R+R) (f (values B X.s x i t) - t • A x i) := by
  have ex (x) (i : Fin B.m) : ∃ y : K, X.domain x → ∀ t ≤ B.M i,
      Close ρ (R+R) (f (values B X.s x i t) - t • y) := by
    by_cases hx : X.domain x
    · obtain ⟨hc,hu⟩ := X.eligible hx
      obtain ⟨y,_,hy⟩ := Rectify.interval (M:=B.M i) h (fun t => f (values B X.s x i t))
        (by simp only [values,unary_zero,map_zero]) hL (fun a b hab => by
          rw [← map_add,← map_sub]
          exact hf _ ((hc.axis hn hu i a b hab).mono (by omega)))
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun hs => (hx hs).elim⟩
  choose A hA using ex
  exact ⟨A,fun x hx i => hA x i hx⟩

#print axioms Surface.slopes
end

/-! Compare the four interpolants on every multiple
up to the axis endpoint. Division takes place in the real
error space using the long-period condition. -/
section
variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup K]
  {ρ : E →+ K} {R L₀ : ℝ} {f : G →+ K}

theorem divide (X : Surface j e B F U T) (h : Rectify.Long ρ L₀)
    (hL : 3*(9*R) ≤ L₀) (hf : Carries f ρ U (e+7) R)
    {A : ZMod p → Fin B.m → K}
    (hA : ∀ x, X.domain x → ∀ i t, t ≤ B.M i →
      Close ρ (R+R) (f (values B X.s x i t) - t • A x i))
    {q : ZMod p × ZMod p × ZMod p} (hq : Quad X.domain q)
    (hs : ∀ i t, t ≤ B.M i → Small (e+7) U (alt4 (values B X.s) q i t)) (i : Fin B.m) :
    Close ρ (9*R/B.M i) (alt4 A q i) := by
  apply Rectify.division h hL _ (B.pos i)
  intro t ht
  have h₁ := hA _ hq.1 i t ht
  have h₂ := hA _ hq.2.1 i t ht
  have h₃ := hA _ hq.2.2.1 i t ht
  have h₄ := hA _ hq.2.2.2 i t ht
  have hh := Rectify.sub (hf _ (hs i t ht)) (Rectify.sub (Rectify.sub (h₁.add h₂) h₃) h₄)
  simp only [alt4,Pi.sub_apply,Pi.add_apply,map_sub,map_add,smul_sub,smul_add] at hh ⊢
  convert hh using 1
  · ring
  · abel

#print axioms divide
end

end Cyclic.Orders.Joint.MetricWord
end
