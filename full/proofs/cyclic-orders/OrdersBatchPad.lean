import OrdersBatchPass

/-! Widen the indices once to accommodate a popular
restriction. The row functions and the old error generators stay
unchanged. -/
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

def widen {n m : ℕ} (h : n ≤ m) : Idx n → Idx m :=
  Fin.castLE (Nat.pow_le_pow_right (by decide) h)

lemma widen_inj (h : n ≤ m) : Function.Injective (widen h) := Fin.castLE_injective _

def shrink {n m : ℕ} (h : n ≤ m) := Function.invFun (widen h)

@[simp] lemma shrink_widen (h : n ≤ m) (i : Idx n) : shrink h (widen h i) = i :=
  Function.leftInverse_invFun (widen_inj h) i

omit [Fintype H] in
lemma palette {T : H → Vec v} (hT : Palette n (boxes v e W) T) (h : n ≤ m) :
    Palette m (boxes v e W) T := by
  obtain ⟨P,hP⟩ := hT
  refine ⟨P ∘ shrink h,?_⟩
  intro a b
  obtain ⟨i,hi⟩ := hP a b
  exact ⟨widen h i,by rw [Function.comp_apply,shrink_widen];exact (boxes v e W).mono h hi⟩

def pad (h : n ≤ m) : Family m W e f where
  row a := palette (F.row a) h
  P i := F.P (shrink h i)
  reg i := palette (F.reg (shrink h i)) h
  id a b := widen h (F.id a b)
  label a b x := widen h (F.label a b x)
  value a b i := F.value a b (shrink h i)
  defect a b x i := by
    simp only [shrink_widen]
    exact (F.defect a b x i).mono (by omega)

#print axioms palette
end Cyclic.Orders.Joint.Batch
end
