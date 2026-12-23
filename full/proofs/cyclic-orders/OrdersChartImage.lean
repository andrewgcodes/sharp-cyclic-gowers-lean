import OrdersChartDetect

/-! The candidate list is reduced to its actual fine
components. All its differences stay in the same image. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Scale (columns evaluate bundle)
variable [NeZero p] {Z : ZMod p → Vec r}
  {G : Type} [AddCommGroup G]

namespace Data
variable (A : Data n K C Z)

lemma trimVec_apply (g : Fin r → G) (i : Fin r) :
    A.trimVec g i = evaluate (A.trim (Pi.single i 1)) g := by
  rw [trimVec,pack,columns,AddMonoidHom.comp_apply]
  change _ = Gradient.model g (A.trim (Pi.single i 1))
  congr! 6

def projector : (Fin r → G) →+ (Fin r → G) where
  toFun := A.trimVec
  map_zero' := by
    funext i
    rw [A.trimVec_apply,map_zero]
    rfl
  map_add' f g := by
    funext i
    rw [Pi.add_apply,A.trimVec_apply,A.trimVec_apply,A.trimVec_apply,map_add]

lemma trim_twice (x : Coeff r) : A.trim (A.trim x) = A.trim x := by
  funext i
  by_cases h : ‖A.axis i‖ ≤ radius C <;> simp [A.trim_entry,h]

lemma fixed {g : Fin r → G} (hg : g ∈ A.projector.range) : A.trimVec g = g := by
  obtain ⟨w,rfl⟩ := hg
  funext i
  change A.trimVec (A.trimVec w) i = A.trimVec w i
  rw [A.trimVec_apply,A.trimVec_apply w i]
  unfold trimVec
  rw [pack,Joint.Scale.expand,AddMonoidHom.comp_apply,A.trim_twice]
  rfl

#print axioms fixed
end Data
end Cyclic.Orders.Joint.Chart
end
