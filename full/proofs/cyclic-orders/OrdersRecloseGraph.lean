import OrdersReturnLayerFifth
import OrdersShortFlag
import OrdersUnitsExactFourPrimitive

/-! A large vertical scale forces the short vectors
of an integer graph into the exact real kernel. Its choice
depends on the real readout and need not be effective. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k A t : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (M : ℝ)


def graph : Vec d →ₗ[ℝ] Vec d × V :=
  LinearMap.id.prod (M • χ)

def integers (d : ℕ) := KernelGrid.lattice (0 : Vec d →ₗ[ℝ] Vec 0)

lemma mem_integers (x : Vec d) : x ∈ integers d ↔ integral x := by
  rw [integers,KernelGrid.mem]
  simp

def grid : Submodule ℤ (Vec d × V) :=
  (integers d).map ((graph χ M).restrictScalars ℤ)

lemma graph_mem {x : Vec d} (hx : integral x) : graph χ M x ∈ grid χ M :=
  ⟨x,(mem_integers x).mpr hx,rfl⟩

lemma grid_mem {y : Vec d × V} (hy : y ∈ grid χ M) :
    integral y.1 ∧ y = graph χ M y.1 := by
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨(mem_integers x).mp hx,rfl⟩

lemma graph_finite (B : ℝ) :
    {x : Vec d × V | x ∈ grid χ M ∧ ‖x‖ ≤ B}.Finite := by
  refine ((KernelGrid.finite_ball (0 : Vec d →ₗ[ℝ] Vec 0) B).image (graph χ M)).subset ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := grid_mem χ M hx.1
  exact ⟨x.1,⟨(mem_integers _).mpr h₁,(norm_fst_le _).trans hx.2⟩,h₂.symm⟩

lemma graph_span :
    Submodule.span ℝ (grid χ M : Set (Vec d × V)) = LinearMap.range (graph χ M) := by
  have he : (grid χ M : Set (Vec d × V)) = graph χ M '' (integers d : Set (Vec d)) := rfl
  rw [he,← Submodule.map_span,integers,KernelGrid.span_eq _ (fun _ _ => Coord.integral_zero),
    LinearMap.ker_zero,Submodule.map_top]

lemma graph_rank :
    finrank ℝ (Submodule.span ℝ (grid χ M : Set (Vec d × V))) = d := by
  have hi : Function.Injective (graph χ M) := fun _ _ h => congrArg Prod.fst h
  rw [graph_span,LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]

lemma graph_scale (B : ℝ) : ∃ M : ℝ, ∀ x ∈ grid χ M, ‖x‖ ≤ B → χ x.1 = 0 := by
  obtain ⟨a,ha⟩ := ((KernelGrid.finite_ball (0 : Vec d →ₗ[ℝ] Vec 0) B).image
    (fun x => B / ‖χ x‖)).bddAbove
  let M := |a|+1
  refine ⟨M,?_⟩
  intro x hx hb
  obtain ⟨h₁,h₂⟩ := grid_mem χ M hx
  by_contra he
  have hp : 0 < ‖χ x.1‖ := norm_pos_iff.mpr he
  have hu : B / ‖χ x.1‖ ≤ a :=
    ha ⟨x.1,⟨(mem_integers _).mpr h₁,(norm_fst_le _).trans hb⟩,rfl⟩
  have hm : B / ‖χ x.1‖ < M :=
    hu.trans_lt ((le_abs_self a).trans_lt (lt_add_one _))
  have hh : x.2 = M • χ x.1 := congrArg Prod.snd h₂
  have h₃ := (norm_snd_le x).trans hb
  rw [hh,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ M by unfold M;positivity)] at h₃
  exact (not_lt_of_ge h₃) ((div_lt_iff₀ hp).mp hm)

#print axioms graph_finite
#print axioms graph_rank
#print axioms graph_scale

end Cyclic.Orders.Joint.Reclose
end
