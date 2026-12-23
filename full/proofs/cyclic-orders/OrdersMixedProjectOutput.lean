import OrdersMixedHeightsExtend

/-! Read the difference of two input representatives
as one word. All such words can be used simultaneously with the
terminal coefficient chain. -/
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
open Cyclic.Orders.Joint.Mixed (Checks Leaf Family gate twin scale)
open Coefficients (chain tag)
open Ordered (Idx slice)
variable {f : ZMod p → ZMod p → ZMod p → ℝ}
    {j₀ e₀ s₀ α q : ℕ} {P Q R : Tags p j} {o h a : ZMod p}
open Terminal (Result probes)
variable {M H c α₁ : ℕ} {D : Checks n e j b d f Y} (G : Frozen D B U)

section
def cross (g : ZMod p → ZMod p → ℝ) (x x' y z : ZMod p) :=
  (g x y - g x z) - (g x' y - g x' z)

def weights (B : AxisFamily n Y) (x : ZMod p × ZMod p) :=
  if h : B.tag x.1 = B.tag x.2 then (B.coeff x.1 x.2 h).choose else 0

lemma bounded (hB : Meet.Bounded _ B) (x) (i : Fin B.m) :
    (weights B x i).natAbs ≤ 2^n := by
  unfold weights
  split
  next h => exact ((B.coeff _ _ h).choose_spec.1 i).trans (hB i)
  next => simp

lemma rectangle_cost (hn : 1 ≤ n) (hB : Meet.Bounded _ B)
    {a : ZMod p} (ha : G.domain a) :
    Named p (36*b) (fun y z => ∀ x x', B.tag x = B.tag x' → D.P a x = D.P a x' →
      IBox (2*n+e+1) U (B.D • cross (f a) x x' y z -
        (probes (weights B) (table G a y) (x,x') - probes (weights B) (table G a z) (x,x')))) := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨t,ht⟩ := G.live a c hc
  refine ⟨t,?_⟩
  intro y z hh x x' h₁ h₂
  obtain ⟨h₃,h₄,_⟩ := ht y z hh
  have he : B.D • (Y x-Y x') = ∑ i, weights B (x,x') i • B.v i := by
    simp only [weights,dif_pos h₁]
    exact (B.coeff _ _ h₁).choose_spec.2.2
  have h := cost hn h₄ h₃ h₂ (bounded hB (x,x')) he
  unfold probes
  rw [← Menu.eval_sub]
  exact h

#print axioms bounded
#print axioms rectangle_cost
end

/-! A single suffix collision controls every probe.
The common reference row cancels before the old list and the
terminal progression are joined. -/
section
open Ordered (D_succ D_zero)

omit [NeZero p] in
lemma suffix {I : Type} {g : Row 1 (ZMod p) (I → ℝ)}
    (hg : Ordered.D 1 k g) {A L : ZMod p → I → ℝ}
    (hh : ∀ x i, IBox α W (A (x 0) i - L (x 0) i - g x i)) :
    Named p k (fun y z => ∀ i, IBox (α+1) W ((A y i - A z i) - (L y i - L z i))) := by
  obtain ⟨P,hP⟩ := D_succ.mp hg
  choose u hu using hP
  have he (y : ZMod p) : g (Fin.cons y Fin.elim0) = P (u y) Fin.elim0 :=
    sub_eq_zero.mp (D_zero.mp (hu y))
  refine ⟨u,?_⟩
  intro y z h i
  have h₁ := (hh (Fin.cons y Fin.elim0) i).sub (hh (Fin.cons z Fin.elim0) i)
  rw [he,he,h,sub_sub_sub_cancel_right,sub_sub_sub_comm] at h₁
  exact h₁

lemma unite {x y a b : ℝ} (h₁ : IBox l U (x-a)) (h₂ : IBox l U (y-b))
    (h₃ : IBox k W (a-b)) :
    IBox (max (l+1) k) (Fin.append U W) (x-y) := by
  have h := ((h₁.sub h₂).mono (le_max_left _ k)).append (h₃.mono (le_max_right _ _))
  convert h using 1
  abel

#print axioms suffix
#print axioms unite
end

/-! Cancel the shared terminal label on pairs of
retained rows, simultaneously in the horizontal word and
suffix difference. -/
section
def Pay (j k b : ℕ) (V : Vec r) (g : ZMod p → ZMod p → ℝ) :=
  ∃ u : ZMod p → Idx j, Named p k (fun y z => ∀ x x', u x = u x' → IBox b V (cross g x x' y z))

def probeRow (a y : ZMod p) := probes (weights B) (table G a y)

theorem pay {d₁ : ℕ} {V : Vec d₁} (hn : 1 ≤ n) (hB : Meet.Bounded _ B) {a o : ZMod p} (ha : G.domain a)
    (ho : G.domain o) {g : Row 1 (ZMod p) (ZMod p × ZMod p → ℝ)}
    (hg : Ordered.D 1 k g)
    (hh : ∀ x i, IBox α V (probeRow G a (x 0) i - probeRow G o (x 0) i - g x i)) :
    Pay (n+(j+j)) (36*b+(36*b+k)) (max (2*n+e+2) (α+1))
      (Batch.divide B.D (Fin.append U V)) (f a - f o) := by
  have hc : Fintype.card (Idx n × Idx j × Idx j) = 2^(n+(j+j)) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hc
  have h₀ := suffix (A:=probeRow G a) (L:=probeRow G o) hg hh
  obtain ⟨v,hv⟩ := (rectangle_cost G hn hB ha).pair ((rectangle_cost G hn hB ho).pair h₀)
  refine ⟨fun x => σ (B.tag x,D.P a x,D.P o x),v,?_⟩
  intro y z he x x' hx
  obtain ⟨h₁,h₂,h₃⟩ := hv y z he
  obtain ⟨ht,hp⟩ := Prod.mk.inj (σ.injective hx)
  obtain ⟨hp,hq⟩ := Prod.mk.inj hp
  have h := unite (h₁ x x' ht hp) (h₂ x x' ht hq) (h₃ (x,x'))
  apply Batch.quotient B.dpos
  rw [show cross (f a-f o) x x' y z = cross (f a) x x' y z - cross (f o) x x' y z by
    simp only [cross,Pi.sub_apply];abel,smul_sub]
  exact h

#print axioms pay
end

/-! A relative set of mixed rows has the same
reference and the same progression. Horizontal and suffix
labels are allowed to depend on the row. -/
section
set_option maxHeartbeats 380000 in
theorem output (hn : 1 ≤ n) (hB : Meet.Bounded _ B)
    (hl : n ≤ l) {g : Row 2 (ZMod p) (Vec B.m)}
    (hg : Result p 2 B.m l c M H g)
    (hp : eps k ≤ pr (fun a => G.domain a ∧ slice g a = asRow (table G a))) :
    ∃ (E : ZMod p → Prop) (o : ZMod p) (r : ℕ) (V : Vec r),
      eps (k+M*l) ≤ pr E ∧ r ≤ m + H*(1+c+B.m*l^2) ∧
      ∀ a, E a → Pay (n+(j+j)) (36*b+(36*b+(M*l+M*l))) (max (2*n+e+2) ((2+M)*l+1+1))
        V (f a - f o) := by
  obtain ⟨E,o,r,V,⟨ho,ho'⟩,hE,hr,h⟩ := Terminal.compare hg hp (weights B)
    (fun x i => (bounded hB x i).trans (Nat.pow_le_pow_right (by decide) hl))
  refine ⟨E,o,m+r,Batch.divide B.D (Fin.append U V),hE,Nat.add_le_add_left hr _,?_⟩
  intro a ha
  obtain ⟨⟨hd,hd'⟩,u,hu,hv⟩ := h a ha
  refine pay (V:=V) (α:=(2+M)*l+1) G hn hB hd ho hu ?_
  intro x i
  unfold probeRow
  have h₁ := hv x i
  simp only [hd',ho',asRow] at h₁
  exact h₁

#print axioms output
end

end Cyclic.Orders.Joint.Guide
end
