import SharpGowersSignal
import SharpGowersTwistAction

/-! Three-face weights on the quotient by the graph of an integer matrix. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Lifted
set_option autoImplicit false

variable {d m : ℕ}

variable {M : Mat d m} {P : Z d → Cover d m → ℝ} {Q : Cover d m → ℂ}


theorem lift_lattice (M : Mat d m) (n : Z d) : Ext.lift M (lattice M n) = 0 :=
  (Ext.lift_eq_zero _ _ _).mpr ⟨n,rfl,rfl⟩

theorem same_lift {x y : Cover d m} (h : Ext.lift M x = Ext.lift M y) :
    ∃ n, x = y + lattice M n := by
  have he : x-y ∈ (Ext.lift M).ker := by rw [AddMonoidHom.mem_ker,map_sub,h,sub_self]
  change x-y ∈ ((Ext.lift M).ker : Set _) at he
  rw [Ext.kernel] at he
  obtain ⟨n,hn⟩ := he
  exact ⟨n,by rw [← sub_add_cancel x y, add_comm (x-y) y,← hn]; rfl⟩

theorem lattice_add (M : Mat d m) (a b : Z d) :
    lattice M (a+b) = lattice M a + lattice M b := by
  ext <;> simp [lattice, Matrix.mulVec_add]

namespace Data
variable (h : Data M P Q)
include h

theorem norm_lift (x : Cover d m) :
    ‖Q x‖ = ‖value M Q (Ext.lift M x)‖ := by
  obtain ⟨n,hn⟩ := same_lift (Ext.lift_sectionRep (Ext.lift M x)).symm
  exact (congrArg norm ((congrArg Q hn).trans (h.transform n _))).trans
    (by rw [norm_mul,Twist.phase_norm,one_mul]; rfl)

theorem value_meas : Measurable (value M Q) :=
  h.meas.comp (Ext.measurable_sectionRep M)

theorem J_meas :
    Measurable (fun r : (Ext M × Ext M × Ext M) × Ext M => J Q r.1.1 r.1.2 r.2) := by
  have hq := h.meas
  unfold J Gowers.delta
  fun_prop

theorem J_norm (z : Ext M) (q : Ext M × Ext M) (x : Ext M) :
    ‖J Q z q x‖ = ‖Overlap.corners (Signal.envelope (value M Q) z)
      (Signal.envelope (value M Q) z) q x‖ := by
  simp only [J, Gowers.delta,norm_mul,Complex.norm_conj,h.norm_lift,map_add,Ext.lift_sectionRep,
    Overlap.corners,Signal.envelope_norm]
  simp only [add_comm, add_left_comm]
  ring

theorem frame : Signal.Frame (Ext.μ M) (value M Q) (J Q) :=
  ⟨h.value_meas,fun _ => h.one _,h.integrable,h.mass,h.J_meas,fun z q x => (h.J_norm z q x).le⟩

end Data
#print axioms Data.frame
end Cyclic.Sharp.Lifted
