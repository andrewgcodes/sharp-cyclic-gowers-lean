import OrdersChartUniform
import OrdersRectifyInterpolation

/-! The scaled product of the error maps has the same lower
bound on nonzero periods. No division takes place in the target. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Rectify (Long Admissible Within)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    [Fintype J] {π : E →+ G} {R L : ℝ} {N : J → ℕ} {B : ℕ}

def bundle (π : E →+ G) (N : J → ℕ) : (J → E) →+ (J → G) where
  toFun x i := π ((N i:ℝ)⁻¹ • x i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [smul_add]

def long (h : Long π L) (hN : ∀ i, 1 ≤ N i) : Long (bundle π N) L where
  W := Submodule.pi Set.univ (fun _ => h.W)
  kill x hx := by
    funext i
    exact h.kill _ (h.W.smul_mem _ (hx i (Set.mem_univ _)))
  short x hx he := by
    intro i _
    have hp : 1 ≤ (N i:ℝ) := by exact_mod_cast hN i
    have hm : ‖(N i:ℝ)⁻¹ • x i‖ ≤ L := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (N i:ℝ)⁻¹)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hp)).trans
        ((norm_le_pi_norm x i).trans hx)
    have hu := h.W.smul_mem (N i:ℝ) (h.short _ hm (congrFun he i))
    rwa [smul_inv_smul₀ (by linarith : (N i:ℝ) ≠ 0)] at hu

theorem entries {y : J → G} (hN : ∀ i, 1 ≤ N i) (hR : 0 ≤ R) :
    Close (bundle π N) R y ↔ ∀ i, Close π (R/N i) (y i) := by
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    have hp : (0:ℝ) < N i := Nat.cast_pos.mpr (hN i)
    refine ⟨(N i:ℝ)⁻¹ • x i,?_,rfl⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans hx) (by positivity)
  intro h
  unfold Close at h
  choose v hv he using h
  refine ⟨fun i => (N i:ℝ) • v i,?_,?_⟩
  · refine (pi_norm_le_iff_of_nonneg hR).mpr ?_
    intro i
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (hN i))).mp (hv i)
  funext i
  change π ((N i:ℝ)⁻¹ • (N i:ℝ) • v i) = y i
  rw [inv_smul_smul₀ (Nat.cast_pos.mpr (hN i)).ne',he]

#print axioms long
#print axioms entries
end Cyclic.Orders.Joint.Scale
end
