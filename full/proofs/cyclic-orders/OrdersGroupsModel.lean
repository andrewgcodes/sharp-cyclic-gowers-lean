import OrdersGroupsQuad

/-! The vector extension has literal agreement on one
popular set. Its error rank is the same as for a single output,
including when two coordinates happen to be equal. -/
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

open Stencil (boxes bits)
open Cyclic.Counting (size num)

theorem energy :
    eps (4*n) * size (ZMod p)^3 ≤ num ((boxes (Count v B.m) (e+7) U).inQuad G.domain (view G)) := by
  have h := quads G
  rw [Cube.le_pr,Counting.size_prod,Counting.size_prod,← pow_two,← pow_succ'] at h
  refine h.trans (Counting.num_inj (fun z => ((z.1,z.2.2),(z.1+z.2.1-z.2.2,z.2.1))) ?_ ?_)
  · rintro ⟨a,b,c⟩ ⟨⟨ha,hb,hc,hd⟩,he⟩
    refine ⟨ha,hc,hd,hb,by dsimp;abel,?_⟩
    intro i
    obtain ⟨z,hz,hv⟩ := he i
    refine ⟨z,fun k => by rw [one_mul];exact hz k,?_⟩
    simp only [alt4,Pi.sub_apply,Pi.add_apply] at hv
    simp only [Pi.sub_apply]
    rw [← hv]
    abel
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ _ _ he
  simp only [Prod.mk.injEq] at he
  rw [he.1.1,he.1.2,he.2.2]


theorem model (hn : 1 ≤ n) :
    ∃ g : ZMod p → Vec (Count v B.m),
      eps (6*(4*n)) ≤ pr (fun a => G.domain a ∧ g a = view G a) ∧
      Walks.Palette (bits n) (boxes (Count v B.m) (e+7) U) g := by
  obtain ⟨g,_,hp,P,hP⟩ := Ordered.Graph.model _ _ _ (show 1 ≤ 4*n by omega) (energy G)
  refine ⟨g,hp,fun i => g (P i).1+g (P i).2-g ((P i).1+(P i).2),?_⟩
  intro a b
  obtain ⟨i,hi⟩ := hP a b
  exact ⟨i,(boxes (Count v B.m) (e+7) U).mono (show 416 ≤ bits n by unfold bits;omega) hi⟩


#print axioms energy
#print axioms model
end Cyclic.Orders.Joint.Groups
end
