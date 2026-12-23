import OrdersMixedHeightsRows

/-! Use one scalar list for the earlier row errors
and the errors measured at the four chosen totals. -/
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

section
omit [NeZero p] in
lemma widen {φ : Row 1 (ZMod p) (Vec r)}
    (h : chain (boxes r e W) 1 j φ) (U : Vec m)
    (h₀ : 1 ≤ n) (hj : j ≤ n) (he : j+e ≤ b) :
    chain (boxes r b (Fin.append W U)) 1 n φ := by
  obtain ⟨_,P,_,hP⟩ := h
  refine ⟨fun _ => trivial,P ∘ Batch.shrink hj,fun _ => trivial,?_⟩
  intro x y
  obtain ⟨k,hk⟩ := hP x y
  refine ⟨Batch.widen hj k,?_⟩
  rw [Function.comp_apply,Batch.shrink_widen]
  intro i
  have hh := Walks.from_radius (W:=W) (e:=e) (t:=j) (hk i) Nat.lt_two_pow_self.le
  have ht := (hh.mono he).append (IBox.zero U b)
  rw [add_zero] at ht
  obtain ⟨z,hz,hu⟩ := ht
  exact ⟨z,fun a => (hz a).trans (Nat.le_mul_of_pos_left _ h₀),hu⟩

omit [NeZero p] in
lemma tag_of_named {φ : ZMod p → Vec r}
    (h : Named p j (fun y z => ∀ i, IBox e U (φ y i - φ z i)))
    (W : Vec d) (h₀ : 1 ≤ n) (hj : j ≤ n) (he : e ≤ b) :
    tag (boxes r b (Fin.append W U)) 1 n (asRow φ) := by
  obtain ⟨t,ht⟩ := h
  let s := Batch.widen hj ∘ t
  let o := Function.invFun s
  refine ⟨fun k _ => φ (o k),?_⟩
  intro x
  refine ⟨s x,?_⟩
  intro i
  have hx : t x = t (o (s x)) :=
    Batch.widen_inj hj (Function.invFun_eq (f:=s) (Set.mem_range_self x)).symm
  have hh := (IBox.zero W b).append ((ht _ _ hx i).mono he)
  rw [zero_add] at hh
  obtain ⟨z,hz,hu⟩ := hh
  exact ⟨z,fun a => (hz a).trans (Nat.le_mul_of_pos_left _ h₀),hu⟩

#print axioms widen
#print axioms tag_of_named
end

/-! Extend the vector of axis values to a whole
two-variable chain. The agreement set is common for every suffix
input and every axis. -/
section
open Ordered (extendCost glue slice_glue)
open Coefficients (chain_bounds tag_bounds)
open NearFour.Slope (Quad alt4)

theorem extend {D : Checks n e j b d (Cyclic.Orders.Joint.Mixed.scale q f) Y}
    (G : Frozen D B U) (F : Family j₀ e₀ W f)
    (ht : 1 ≤ j₀) (hq : q ≤ 2^s₀)
    (hl : 4*n ≤ l) (hj : j₀+(j₀+j₀) ≤ l) (hb : 144*b ≤ l)
    (h₁ : j₀+(j₀+j₀)+side n s₀ j₀ e₀ ≤ α) (h₂ : e+8 ≤ α) :
    ∃ g : Row 2 (ZMod p) (Vec B.m), chain (boxes B.m α (Fin.append W U)) 2 (extendCost*l) g ∧
      eps (extendCost*l) ≤ pr (fun a => G.domain a ∧ slice g a = asRow (table G a)) := by
  let X := fun a => asRow (table G a)
  let V := boxes B.m α (Fin.append W U)
  have h₀ : 1 ≤ l := by omega
  have hr (a) (_ : G.domain a) : chain V 1 l (X a) :=
    widen (axis_chain F ht hq B D.P D.Q D.R G.o G.w.1.2 a) U h₀ hj h₁
  have hp : eps l ≤ pr (fun z : ZMod p × ZMod p × ZMod p =>
      G.domain z.1 ∧ G.domain z.2.1 ∧ G.domain z.2.2 ∧ G.domain (z.1+z.2.1-z.2.2) ∧
      tag V 1 l (X z.1 + X z.2.1 - X z.2.2 - X (z.1+z.2.1-z.2.2))) := by
    refine (eps_le hl).trans ((quads G).trans (Cube.pr_mono ?_))
    intro z hz
    obtain ⟨⟨ha,hb',hc,hd⟩,hv⟩ := hz
    exact ⟨ha,hb',hc,hd,tag_of_named (φ:=alt4 (table G) z) hv W h₀ hb h₂⟩
  have t := tag_bounds (H:=ZMod p) V 1
  obtain ⟨Z,hZ,hP,ha,_⟩ := (chain_bounds V 1).extend t h₀ G.domain X hr (t.episodes _ _ hp)
  exact ⟨glue Z,Coefficients.chain_succ.mpr (by simp only [slice_glue];exact ⟨hZ,hP⟩),
    by simpa only [slice_glue] using ha⟩

#print axioms extend
end

end Cyclic.Orders.Joint.Guide
end
