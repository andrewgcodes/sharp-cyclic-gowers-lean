import OrdersCornerWordFour
import OrdersDriftRestore

/-! Each target element has a fixed real representative
up to a unit connected error. Choosing once per value preserves
the number of possible coarse labels. -/
noncomputable section
namespace Cyclic.Orders.Joint.Corners
open Finset
open Coefficients.Grid (grid Product)
open Cube (pr)
open Menu (eval cost)
open NearFour.Metric (Close)
open Denom.Exact (ev IBox)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k d m n : ℕ} {I H V E : Type}
  [AddCommGroup H] [AddCommGroup V] [NormedAddCommGroup E]



open NearFour (Vec)
open NearFour.Slope (read Gap)
open Joint.Drift (step real Space project)
variable {r a b L : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)}

theorem represent (g : Space U W) : ∃ x : ℝ, Close (step U W) 1 (g-real U W x) := by
  obtain ⟨⟨a,b⟩,hg⟩ := QuotientAddGroup.mk'_surjective (Drift.relations U W) g
  change project U W (a,b) = g at hg
  let t : Vec r := fun i => Int.fract (b i)
  refine ⟨a-read U t,t,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    change ‖Int.fract (b i)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  rw [← hg]
  change step U W t = project U W (a,b) - project U W (a-read U t,0)
  rw [← map_sub,Drift.equality]
  refine ⟨by simp,0,W.zero_mem,?_⟩
  simp only [Prod.snd_sub,sub_zero,add_zero]
  intro i
  refine ⟨-⌊b i⌋,?_⟩
  simp only [Pi.sub_apply,t,Int.fract,Int.cast_neg]
  abel

def scalar (g : Space U W) : ℝ := (represent g).choose

lemma residual (g : Space U W) : Close (step U W) 1 (g-real U W (scalar g)) :=
  (represent g).choose_spec

theorem labels [Fintype I] (f : I → Space U W) :
    (Cube.values (scalar ∘ f)).card ≤ (Cube.values f).card := by
  have h : Cube.values (scalar ∘ f) ⊆ (Cube.values f).image scalar := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem scalar (Cube.value_mem f i)
  exact (Finset.card_le_card h).trans Finset.card_image_le

#print axioms represent
#print axioms labels
end Cyclic.Orders.Joint.Corners
end
