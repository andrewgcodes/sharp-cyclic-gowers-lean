import OrdersBatchPrivate

/-! Each scalar projection has its own error coefficients
and uses exactly the common horizontal and vertical labels. -/
noncomputable section
namespace Cyclic.Orders.Joint.Batch
open Finset
open Cube (pr pr_mono)
open Sharp (eps)
open Denom.Exact (IBox)
open NearFour (Vec Formal)
open NearFour.Three (box_neg box_add box_sub)
open Walks (Palette)
open Stencil (boxes)
open Menu (eval cost)
open Ordered (Idx)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n v p A d e r k l j b s m : ℕ} [NeZero p]
  {I H : Type} [AddCommGroup I] [Fintype I] [AddCommGroup H] [Fintype H]
  {W : Vec d} {U : Vec r} {f : I → H → Vec v}


variable (F : Family n W e f) (R : Rows s W f)

def project (f : I → H → Vec v) (i : Fin v) (a : I) (x : H) := f a x i

omit [Fintype H] in
lemma project_palette {g : H → Vec v} (h : Palette n (boxes v e W) g) (i : Fin v) :
    Palette n (NearFour.Exact.Spectral.boxBalls e W) (fun x => g x i) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨fun b => t b i,?_⟩
  intro x y
  obtain ⟨a,ha⟩ := ht x y
  exact ⟨a,ha i⟩

def family (i : Fin v) : Stack.Family n W e (project f i) where
  regular a := project_palette (F.row a) i
  P u x := F.P u x i
  reg u := project_palette (F.reg u) i
  id := F.id
  label := F.label
  value a b j := F.value a b j i
  defect a b x := F.defect a b x i

omit [AddCommGroup H] in
lemma eval_scale (a : I) (w : Formal H) (i : Fin v) :
    (w.eval (fun x => R.q • f a x)) i = R.q • w.eval (project f i a) := by
  rw [Formal.eval_apply]
  let L : ℝ →+ ℝ := AddMonoidHom.mk' (fun x => R.q • x) (fun x y => smul_add _ x y)
  exact Formal.eval_map w L (project f i a)

#print axioms project_palette
#print axioms eval_scale
end Cyclic.Orders.Joint.Batch
end
