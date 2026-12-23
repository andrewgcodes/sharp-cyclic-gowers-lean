import OrdersTripletLeafBounds
import OrdersOrderedMetric

/-! Use one metric on complete two-variable rows.
Its horizontal label and its suffix label may be chosen
independently, with the same scalar list in the residual. -/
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
open Cyclic.Orders.Joint.Mixed (Leaf)
open Walks (Palette)
open Menu (eval)
open NearFour.Slope (alt4)
open Cyclic.Orders.Joint.Guide (Pay)
variable {φ ψ : ZMod p → ZMod p → ℝ}
open Ordered (Bounds Tab)
open Coefficients (Err err_bounds pointBalls)

section
def atRow (φ : ZMod p → ZMod p → ℝ) : Tab 0 1 (ZMod p) ℝ :=
  fun _ x y => φ x (y 0)

def E (W : Vec d) (e n : ℕ) (φ : ZMod p → ZMod p → ℝ) :=
  Err 0 1 n ((boxBalls e W).near n) (atRow φ)

omit [NeZero p] in
theorem error_bounds (e : ℕ) (W : Vec d) :
    Bounds (E (p:=p) W e) where
  zero n := (err_bounds (H:=ZMod p) (boxBalls e W) 0 1).zero n
  mono h hn := (err_bounds (H:=ZMod p) (boxBalls e W) 0 1).mono h hn
  add h g := (err_bounds (H:=ZMod p) (boxBalls e W) 0 1).add h g
  sub h g := (err_bounds (H:=ZMod p) (boxBalls e W) 0 1).sub h g

#print axioms error_bounds
end

/-! Extract the two separate label functions needed
for the mixed row hypothesis from a single metric error. -/
section
omit [NeZero p] in
lemma extract (h : E W e n φ) :
    ∃ (x y : ZMod p → Idx n) (Q : Idx n → ZMod p → ℝ) (R : ZMod p → Idx n → ℝ),
      ∀ a b, IBox (n+e) W (φ a b-Q (x a) b-R a (y b)) := by
  obtain ⟨Q,x,R,hR⟩ := Coefficients.err_zero.mp h
  choose y hy using hR
  refine ⟨x,y,fun k b => Q k (Fin.cons b Fin.elim0),fun a k => R k Fin.elim0 a,?_⟩
  intro a b
  exact Walks.from_radius (W:=W) (e:=e) (t:=n) (hy b a) Nat.lt_two_pow_self.le

#print axioms extract
end

/-! Applying the joint suffix palette to all
horizontal differences incurs a single enlargement of the
precision of the residual box. -/
section
def change (φ : ZMod p → ZMod p → ℝ) (u : ZMod p → ZMod p) :
    Row 1 (ZMod p) (ZMod p → ℝ) := fun y x => φ x (y 0) - φ (u x) (y 0)

lemma old_mono {x : ℝ} (h : (boxBalls e W).near n x) (he : e ≤ b) :
    (boxBalls b W).near n x := by
  obtain ⟨z,hz,hh⟩ := h
  exact ⟨z,fun i => (hz i).trans (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) he)),hh⟩

lemma enlarge_row (h : RowOK W e n φ) (he : e ≤ b) : RowOK W b n φ := by
  obtain ⟨F⟩ := h
  refine ⟨⟨F.r,F.z,F.C,F.tuple,?_,F.formula⟩⟩
  obtain ⟨P,hP⟩ := F.row
  refine ⟨P,?_⟩
  intro a c
  obtain ⟨i,hi⟩ := hP a c
  exact ⟨i,fun j => old_mono (hi j) he⟩

lemma changed (h : RowOK W e n φ) (hn : 1 ≤ n) (he : 2*n+(n+e)+1 ≤ b)
    (u : ZMod p → ZMod p) :
    chain (pointBalls (ZMod p) (boxBalls b W)) 1 n (change φ u) := by
  obtain ⟨F⟩ := h
  obtain ⟨P,hP⟩ := F.row
  refine ⟨fun _ => trivial,fun i _ x => eval (P i) (F.z x) - eval (P i) (F.z (u x)),
    fun _ => trivial,?_⟩
  intro y z
  obtain ⟨i,hi⟩ := hP y z
  refine ⟨i,?_⟩
  intro x
  have hh (a) : IBox (2*n+(n+e)) W
      (φ a y + φ a z - φ a (y+z) - eval (P i) (F.z a)) := by
    have ht := Stencil.combine (a:=F.C y + F.C z - F.C (y+z) - P i)
      (k:=n+e) (V:=W) (fun j => Walks.from_radius (hi j) Nat.lt_two_pow_self.le)
      F.tuple.1 (F.tuple.2.1 a)
    rw [F.formula,F.formula,F.formula]
    simpa only [eval,Pi.add_apply,Pi.sub_apply,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib] using ht
  have ht := ((hh x).sub (hh (u x))).mono he
  obtain ⟨c,hc,heq⟩ := ht
  refine ⟨c,fun i => (hc i).trans (Nat.le_mul_of_pos_left _ hn),?_⟩
  rw [← heq]
  change (φ x y-φ (u x) y)+(φ x z-φ (u x) z)-(φ x (y+z)-φ (u x) (y+z))-
    (eval (P i) (F.z x)-eval (P i) (F.z (u x))) = _
  abel

#print axioms enlarge_row
#print axioms changed
end

/-! Pass from a single horizontal label on the common first-index subset to two global labels. -/
section
theorem promote (h : RowOK W e n φ) (hn : 1 ≤ n)
    (he : 2*n+(n+e)+1 ≤ b) {m : ℕ} (hm : m ≤ b)
    {S : ZMod p → Prop} (hs : eps n ≤ pr S) (u : ZMod p → Idx n)
    (hp : ∀ a, S a → ∀ x x', u x = u x' → IBox m W (φ x a - φ x' a)) :
    E W b (Ordered.vanishCost 1*n) φ := by
  let r := Function.invFun u
  have hc := changed h hn he (fun x => r (u x))
  have hq : eps n ≤ pr (fun z => (pointBalls (ZMod p) (boxBalls b W)).near n
      (change φ (fun x => r (u x)) z)) := by
    rw [← Ordered.pr_cons]
    refine (hs.trans_eq (Cube.pr_pad S (Fin 0 → ZMod p)).symm).trans (Cube.pr_mono ?_)
    intro z hz x
    have hv := hp z.1 hz x (r (u x)) (Function.invFun_eq (f:=u) (Set.mem_range_self x)).symm
    obtain ⟨c,hc,ht⟩ := hv.mono hm
    exact ⟨c,fun i => (hc i).trans (Nat.le_mul_of_pos_left _ hn),ht⟩
  have hT := Coefficients.vanish hc hn hq
  have hw : n ≤ Ordered.vanishCost 1*n := by norm_num [Ordered.vanishCost];omega
  apply Coefficients.err_zero.mpr
  refine ⟨fun i z => φ (r (Batch.shrink hw i)) (z 0),Batch.widen hw ∘ u,?_⟩
  simp only [Function.comp_apply,Batch.shrink_widen]
  exact hT

#print axioms promote
end

end Cyclic.Orders.Joint.Triplet
end
