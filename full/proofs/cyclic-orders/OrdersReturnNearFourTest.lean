import OrdersReturnNearFourFreeze
import OrdersReturnNearFourRecover
import OrdersNearFourWordDefs

/-! Rectangle cancellation gives unrestricted quadruples of first
labels. Apply the interval and torus readout only after this selection. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}

open Denom.Exact (IBox)
open Three (box_sub)
variable [NeZero p] {Y : ZMod p → Vec r} {B : AxisFamily n Y}
  {F : ZMod p → ZMod p → ℝ} {U : Vec d}

def Surface.domain (R : Surface j e B F U) (a : ZMod p) := ∃ b, R.E (a,b)

lemma Surface.eligible (R : Surface j e B F U) {a} (ha : R.domain a) :
    Compatible n e Y U (R.s a) ∧ Usable B (R.s a) := by
  obtain ⟨b,hb⟩ := ha
  exact ⟨(R.live _ _ hb).1,(R.live _ _ hb).2.1⟩

lemma Surface.quads (R : Surface j e B F U) :
    eps (4*n) ≤ pr (fun q => Slope.Quad R.domain q ∧
      ∀ i k, k ≤ B.M i → IBox (e+7) U (Slope.alt4 (values B R.s) q i k)) := by
  let P := fun (a u : ZMod p) => R.E (a-u,u)
  have hp : eps n ≤ pr (fun z : ZMod p × ZMod p => P z.1 z.2) := by
    rw [Cube.pr_pair_rev P]
    have h := R.pop
    rw [Ordered.pr_snd] at h
    refine h.trans_eq (Law.avg_congr _ ?_)
    exact fun u _ => (Cube.pr_shift_sub (fun a => R.E (a,u)) u).symm
  apply Return.rectangles P _ hp
  intro a b u v ha hb hc hd
  simp only [Slope.Quad,Slope.alt4,Pi.sub_apply,Pi.add_apply,show a-u+(b-v)-(b-u)=a-v by abel]
  refine ⟨⟨⟨u,ha⟩,⟨v,hd⟩,⟨u,hb⟩,⟨v,hc⟩⟩,?_⟩
  intro i k hk
  have hrow (t w) (ht : P t w) :
      IBox (e+5) U (values B R.s (t-w) i k + R.g w i k + R.h (R.v-t) i k - R.w i k) := by
    have hh := (R.live (t-w) w ht).2.2 i k hk
    rwa [show R.v-(t-w)-w = R.v-t by abel] at hh
  have h := box_sub (box_sub (hrow a u ha) (hrow b u hb)) (box_sub (hrow a v hc) (hrow b v hd))
  convert h using 1
  abel

def Readout : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {m r j e d : ℕ}, 1 ≤ m → 4*m ≤ A*n → e+7 ≤ A*n → j ≤ A*n → d ≤ 2^(A*n) →
    ∀ {F : ZMod p → ZMod p → ℝ} {Y : ZMod p → Vec r}
      {B : AxisFamily m Y} {U : Vec d},
      Surface j e B F U → Nonempty (Matched (C*n) d F)

theorem readout (hw : Slope.Words) : Readout := by
  intro A ha
  obtain ⟨C,hC,h⟩ := hw A ha
  refine ⟨C+(A+A),by omega,?_⟩
  intro n hn
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  intro p _ hp m r j e d hm hm' he hj hd F Y B U T
  let eq := fun a x y => (T.s a).own x = (T.s a).own y ∧ B.tag x = B.tag y
  have hb : B.m ≤ 2^(A*n) := B.size.trans
    ((by omega : m ≤ A*n).trans Nat.lt_two_pow_self.le)
  have haxis (a) (ha : T.domain a) (i) (x y : ℕ) (hxy : x+y ≤ B.M i) :
      IBox (A*n) U (values B T.s a i x + values B T.s a i y - values B T.s a i (x+y)) :=
    ((T.eligible ha).1.axis hm (T.eligible ha).2 i x y hxy).mono (by omega)
  have hq : eps (A*n) ≤ pr (fun q => Slope.Quad T.domain q ∧
      ∀ i k, k ≤ B.M i → IBox (A*n) U (Slope.alt4 (values B T.s) q i k)) :=
    (eps_le hm').trans (T.quads.trans (pr_mono fun _ h =>
      ⟨h.1,fun i k hk => (h.2 i k hk).mono he⟩))
  have heq (a) (ha : T.domain a) (x y) (hxy : eq a x y) :
      ∃ l : Fin B.m → ℤ, (∀ i, (l i).natAbs ≤ B.M i) ∧
        (∀ i, (l i:ℝ) = B.B (B.Z x - B.Z y) i) ∧
        IBox (A*n) U ((B.D:ℝ) * (F a x - F a y) -
          ∑ i, (l i).sign • values B T.s a i (l i).natAbs) := by
    obtain ⟨l,hl,he',hbox⟩ := (T.eligible ha).1.represent hm (T.eligible ha).2 x y hxy.1 hxy.2
    rw [T.f a] at hbox
    exact ⟨l,hl,he',hbox.mono (by omega)⟩
  obtain ⟨S,_,hS,r',Z,hZ,U',P,Q,hr⟩ := hR hp hd hb U B.M B.pos T.domain (values B T.s)
    (fun _ _ _ => unary_zero _ _ _) haxis hq B.D B.dpos F B.Z B.B eq heq
  have hw' : (C+(A+A))*n = C*n+(A*n+A*n) := by rw [add_mul,add_mul]
  choose tag htag using fun a => encode_type (fun x => ((T.s a).own x,B.tag x))
    (show Fintype.card (Tag j × Fin (2^m)) ≤ 2^((C+(A+A))*n) by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← pow_add]
      exact power_mono (by omega))
  refine ⟨⟨S,(eps_le (by omega)).trans hS,tag,r',B.s,Z,B.Z,
    lift_up hZ (by omega),lift_up B.lift (by omega),U',P,Q,?_⟩⟩
  intro a ha x y hh
  obtain ⟨z,hz,h₁,h₂⟩ := hr a ha x y (Prod.mk.inj (htag a x y hh))
  exact ⟨z,fun i => (hz i).trans (pow_le_pow_right₀ (by norm_num) (by omega)),h₁,h₂⟩

#print axioms Surface.quads
#print axioms readout
end PairProof
end Cyclic.Orders.NearFour
end
