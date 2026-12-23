import OrdersGroupsJoint

/-! The four rectangle positions are identical for
all components. Their three-term equations may have distinct
constants and partner functions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Groups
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

open CommonTest (Laws)
open Batch (project)
open Cyclic.Orders.NearFour.PairProof
open Rect (fixBox Samples)
open Cube (pr_mono)
variable {v h : ℕ} {F : ZMod p → ZMod p → Vec v} {Y : ZMod p → Vec r}
  {B : AxisFamily n Y} {U : Vec d}


variable (G : Series j e B F U)
open NearFour.Slope (alt4 Quad)
open Three (box_sub)
open Stencil (height)

def Series.domain (a : ZMod p) := ∃ b, G.E (a,b)

abbrev Count (v r : ℕ) := Fintype.card (Fin v × Fin r)

def view (G : Series j e B F U) (a : ZMod p) : Vec (Count v B.m) :=
  fun i =>
    let z := (Fintype.equivFin (Fin v × Fin B.m)).symm i
    height B ((G.row z.1).s a) z.2

lemma view_apply (t : Fin v) (a : ZMod p) (i : Fin B.m) :
    view G a (Fintype.equivFin _ (t,i)) = height B ((G.row t).s a) i := by
  let σ := Fintype.equivFin (Fin v × Fin B.m)
  change height B ((G.row (σ.symm (σ (t,i))).1).s a) (σ.symm (σ (t,i))).2 = _
  rw [σ.symm_apply_apply]

theorem quads :
    eps (4*n) ≤ pr (fun q => Quad G.domain q ∧ ∀ i, IBox (e+7) U (alt4 (view G) q i)) := by
  let P := fun (a u : ZMod p) => G.E (a-u,u)
  have hp : eps n ≤ pr (fun z : ZMod p × ZMod p => P z.1 z.2) := by
    rw [Cube.pr_pair_rev P]
    have h := G.pop
    rw [Ordered.pr_snd] at h
    refine h.trans_eq (Law.avg_congr _ ?_)
    exact fun u _ => (Cube.pr_shift_sub (fun a => G.E (a,u)) u).symm
  apply Return.rectangles P _ hp
  intro a b u w ha hb hc hd
  simp only [Quad,alt4,Pi.sub_apply,Pi.add_apply,show a-u+(b-w)-(b-u)=a-w by abel]
  refine ⟨⟨⟨u,ha⟩,⟨w,hd⟩,⟨u,hb⟩,⟨w,hc⟩⟩,?_⟩
  intro j
  obtain ⟨⟨t,i⟩,rfl⟩ := (Fintype.equivFin (Fin v × Fin B.m)).surjective j
  let R := G.row t
  have hrow (x y) (ht : P x y) :
      IBox (e+5) U (height B (R.s (x-y)) i + R.g y i 1 + R.h (R.v-x) i 1 - R.w i 1) := by
    have hx : R.E (x-y,y) := by unfold R;rw [G.same];exact ht
    have hh := (R.live (x-y) y hx).2.2 i 1 (B.pos i)
    rwa [show R.v-(x-y)-y = R.v-x by abel] at hh
  have h := box_sub (box_sub (hrow a u ha) (hrow b u hb)) (box_sub (hrow a w hc) (hrow b w hd))
  simp only [view_apply]
  unfold R at h
  convert h using 1
  abel

#print axioms quads
end Cyclic.Orders.Joint.Groups
end
