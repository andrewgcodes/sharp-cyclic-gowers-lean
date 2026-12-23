import OrdersStencilRange

/-! An equation at the first positive point of each
axis supplies a single simultaneous energy estimate for the
vector of all heights. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stencil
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

open Cyclic.Orders.NearFour.PairProof (Slot Compatible Usable Realized unaryValue Surface values)
open Formal (Valid)
open Menu (eval cost)
variable {Y : ZMod p → Vec r} {B : AxisFamily n Y} {s : Slot p j} {U : Vec d}
  {F : ZMod p → ZMod p → ℝ}


open Cyclic.Orders.NearFour.Slope (Quad alt4)
open NearFour.Exact.Spectral (boxBalls)
open Cyclic.Counting (size num)
variable (R : Surface j e B F U)

def column (a : ZMod p) := height B (R.s a)

theorem energy :
    eps (4*n) * size (ZMod p)^3 ≤ num ((boxes B.m (e+7) U).inQuad R.domain (column R)) := by
  have h := R.quads
  rw [Cube.le_pr,Counting.size_prod,Counting.size_prod,← pow_two,← pow_succ'] at h
  refine h.trans (Counting.num_inj (fun z => ((z.1,z.2.2),(z.1+z.2.1-z.2.2,z.2.1))) ?_ ?_)
  · rintro ⟨a,b,c⟩ ⟨⟨ha,hb,hc,hd⟩,he⟩
    refine ⟨ha,hc,hd,hb,by dsimp;abel,?_⟩
    intro i
    obtain ⟨z,hz,hv⟩ := he i 1 (B.pos i)
    refine ⟨z,fun k => by rw [one_mul];exact hz k,?_⟩
    simp only [alt4,PairProof.values,Pi.sub_apply,Pi.add_apply] at hv
    simp only [column,height,Pi.sub_apply]
    rw [← hv]
    abel
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ _ _ he
  simp only [Prod.mk.injEq] at he
  rw [he.1.1,he.1.2,he.2.2]

#print axioms energy
end Cyclic.Orders.Joint.Stencil
end
