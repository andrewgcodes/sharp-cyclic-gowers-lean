import SharpControlModeMatrix
import SharpDenomGaugeKernel

/-!
# The passive coset chart in actual ordered coordinates

The active projection and its section come from an integral split.
The passive and vertical lifts are rational. This construction does
not assume independence of the anchor from the middle rows.
-/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Finset Module
open scoped Matrix
set_option autoImplicit false
variable {d k : ℕ} (G : Model d) (χ : Z (count G 3))
  (l₀ : MidFreq G) {W : Submodule ℚ (LabelQ G)} (β : Nil.FinBasis W)
  (U : Split (M G χ))
  {Tf : Submodule ℚ (VecQ (count G 1))} (P : PassiveProjection G χ Tf k)
  (hR : Radical G χ W (realSpace Tf))
  (ho : ∀ z ∈ realSpace Tf, ∀ x, obstruction G χ l₀ x z = 0)

def chart : Transfer.QuotChart G (M G χ).rank none (matrix G χ l₀ β P) where
  a g := active G χ U (part G 1 g)
  x g := passive G χ U P (part G 1 g)
  v := center G χ l₀ β
  sec := sectionMap G χ U
  a_deg := weighted_active G χ U
  x_deg := weighted_passive G χ U P
  v_deg := weighted_center G χ l₀ β
  a_sec := section_active G χ U
  x_sec := section_passive G χ U P
  rational := section_rat G χ U
  passive := fun _ _ hg hh => passive_law G χ l₀ β P U hR ho
    ((active_iff G χ U _).mp hg) ((active_iff G χ U _).mp hh)
  normal := by
    intro g hg hx hv u
    have h := (active_iff G χ U _).mp hg
    have ht := (passive_iff G χ U P h).mp hx
    rw [section_expr]
    exact stable G χ l₀ β hR ho ht hv _

theorem chart_kernel (g : Vec d) :
    (chart G χ l₀ β U P hR ho).Kernel g ↔ K G χ l₀ W (realSpace Tf) g := by
  change (active G χ U (part G 1 g) = 0 ∧ passive G χ U P (part G 1 g) = 0 ∧
    center G χ l₀ β g = 0) ↔ _
  rw [active_iff,center_iff]
  refine ⟨fun h => ⟨(passive_iff G χ U P h.1).mp h.2.1,h.2.2⟩,fun h => ?_⟩
  exact ⟨hR.passive h.1,(passive_iff G χ U P (hR.passive h.1)).mpr h.1,h.2⟩

theorem chart_section : (chart G χ l₀ β U P hR ho).Representatives := by
  obtain ⟨Z,hZ,hz,hv⟩ := center_lifts G χ l₀ β
  apply (chart G χ l₀ β U P hR ho).representatives (horizontalLift G χ P) Z
    (lift_rational G χ P) hZ (lift_active G χ U P) _ hz (fun g _ _ => hv g)
  intro g _
  let x := passive G χ U P (part G 1 g)
  change (∑ j, x j • passive G χ U P (part G 1 (horizontalLift G χ P j))) = x
  simp only [lift_passive,unit_expansion]

include U hR ho in
theorem kernel_model {D : ℕ}
    (hd : Sparse.Shift.dim (Fin k) (fun i =>
      (matrix G χ l₀ β P i - (matrix G χ l₀ β P i)ᵀ).rank) (M G χ).rank ≤ D) :
    Transfer.KernelModel G (K G χ l₀ W (realSpace Tf)) D := by
  have he := (chart G χ l₀ β U P hR ho).kernel_model (chart_section G χ l₀ β U P hR ho) hd
  rwa [show (chart G χ l₀ β U P hR ho).Kernel = K G χ l₀ W (realSpace Tf) from
    funext fun g => propext (chart_kernel G χ l₀ β U P hR ho g)] at he

#print axioms chart
#print axioms chart_kernel
#print axioms chart_section
#print axioms kernel_model
end Cyclic.Sharp.Vertical.SparseChart
