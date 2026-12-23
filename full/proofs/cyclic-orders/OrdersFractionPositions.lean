import OrdersFractionMargin

/-! Take every exceptional coordinate together with
the complementary moderate ones. The two lists are disjoint
and neither list repeats a position. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}


open NearFour.Exact.Periods (idx idx_mem subsetVec)

lemma idx_injective (E : Finset (Fin l)) : Function.Injective (idx E) :=
  fun _ _ h => E.equivFin.symm.injective (Subtype.ext h)

def pick (E : Finset (Fin l)) (a : Fin m → Fin (Eᶜ.card)) :
    Fin (E.card+m) → Fin l := Fin.append (idx E) (idx Eᶜ ∘ a)

lemma pick_injective (E : Finset (Fin l)) {a : Fin m → Fin (Eᶜ.card)}
    (ha : Function.Injective a) : Function.Injective (pick E a) := by
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [pick,Fin.append_left,Fin.append_right,Function.comp_apply]
  · exact fun h => congrArg _ (idx_injective E h)
  · intro h
    exact ((mem_compl.mp (idx_mem Eᶜ _)) (h ▸ idx_mem E _)).elim
  · intro h
    exact ((mem_compl.mp (idx_mem Eᶜ _)) (h.symm ▸ idx_mem E _)).elim
  · exact fun h => congrArg _ (ha (idx_injective Eᶜ h))

def onList (a : Fin m → Fin l) (g : ZMod p → ZMod p → Vec l)
    (x y : ZMod p) (j : Fin m) := g x y (a j)

lemma onList_separate {g : ZMod p → ZMod p → Vec l} (a : Fin m → Fin l)
    (hg : Separate D g) : Separate D (onList a g) := by
  constructor
  · intro x i j k v hi hj hk hv he
    exact funext fun b => congrFun (hg.1 x _ _ _ _ hi hj hk hv he) (a b)
  · intro y i j k v hi hj hk hv he
    exact funext fun b => congrFun (hg.2 y _ _ _ _ hi hj hk hv he) (a b)

lemma pick_eval (E : Finset (Fin l)) (a : Fin m → Fin (Eᶜ.card)) (b : Vec m)
    (u v : Vec l) :
    dot (Fin.append (subsetVec E u) b) (v ∘ pick E a) =
      dot (subsetVec E u) (subsetVec E v) + ∑ j, b j * subsetVec Eᶜ v (a j) := by
  rw [Periods.dot_apply,Fin.sum_univ_add,Periods.dot_apply]
  simp only [Function.comp_apply,pick,Fin.append_left,Fin.append_right,subsetVec]

#print axioms pick_injective
#print axioms onList_separate
#print axioms pick_eval

end Cyclic.Orders.Joint.Fraction
end
