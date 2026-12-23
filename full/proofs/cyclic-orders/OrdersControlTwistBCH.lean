import OrdersControlTwistCut
import OrdersShortBCH

/-! The exponent of the automorphy factor is minus one half of
the character of the bracket. This sign comes from translating the
right lattice element back off the sampled point. -/
noncomputable section
namespace Cyclic.Orders.Nil.Frame
open Sharp (Z)
open Sharp.Vertical Slice
set_option autoImplicit false
variable {d r m : ℕ} {G : Model d} {U N : Submodule ℚ (VecQ d)}
  (A : Frame G N r) (χ : Z r) (u : Columns G U m)

/-- Twice the phase of a translated slice. -/
def sliceForm : Form m :=
  LinearMap.mk₂ ℝ (fun x y => -A.βReal χ (extendC G.bracketQ (extendQ u.φ x) (extendQ u.φ y)))
    (by intros; simp only [map_add,LinearMap.add_apply,neg_add])
    (by intros; simp only [map_smul,LinearMap.smul_apply,smul_neg])
    (by intros; simp only [map_add,neg_add])
    (by intros; simp only [map_smul,smul_neg])

def slicePhase (x y : Vec m) : ℝ := A.sliceForm χ u x y / 2

lemma slicePhase_cont : Continuous (Function.uncurry (A.slicePhase χ u)) :=
  (form_cont (A.sliceForm χ u)).div_const _

variable (hU : G.CommInto U U N)
include hU

theorem sliceForm_comm (x y : Vec m) :
    A.sliceForm χ u x y = -A.βReal χ (G.log (G.comm (lifted u x) (lifted u y))) := by
  have hz := hU _ _ (log_lifted u x) (log_lifted u y)
  have hb := G.central_bracket (x := extendQ u.φ x) (y := extendQ u.φ y)
    (fun w => A.central w _ hz) rfl
  rw [sliceForm,LinearMap.mk₂_apply,hb]

theorem slice_shift (F : G.Readout) (q : Vec d) :
    Sharp.Twist.Automorphic (A.slicePhase χ u) (fun _ => 1) (sample u (A.mode F χ) q) := by
  intro x n
  let y := Sharp.Twist.castZ n
  have hz := hU _ _ (log_lifted u x) (log_lifted u y)
  have hb := G.central_bch (x := extendQ u.φ x) (y := extendQ u.φ y)
    (fun w => A.central w _ hz) rfl
  have hl : integral (G.exp (extendQ u.φ y)) := u.lattice y (integral_realZ n)
  have hs := A.column_phase χ F q _ _ _ ((realSpace N).smul_mem (1/2:ℝ) hz) hb hl
  have he : A.slicePhase χ u x y =
      -A.βReal χ ((1/2:ℝ) • G.log (G.comm (lifted u x) (lifted u y))) := by
    rw [slicePhase,A.sliceForm_comm χ u hU,map_smul,smul_eq_mul]
    ring
  rw [one_mul,he,sample,map_add]
  exact hs

theorem slice_conditions {M : Sharp.Twist.IMat m}
    (hM : ∀ i j, (M i j:ℝ) = A.sliceForm χ u (axis i 1) (axis j 1))
    (F : G.Readout) (q : Vec d) :
    Sharp.Twist.Conditions M (A.slicePhase χ u) (fun _ => 1) (sample u (A.mode F χ) q) := by
  refine ⟨(A.slicePhase_cont χ u).measurable,?_,?_,
    A.twist_matrix χ u _ (A.sliceForm_comm χ u hU) hM,fun _ => norm_one,
    (sample_continuous u _ q).measurable,sample_bound u _ q,A.slice_shift χ u hU F q⟩
  · intro x y z
    simp only [slicePhase,map_add,LinearMap.add_apply,add_div]
  intro x y z
  simp only [slicePhase,map_add,add_div]

#print axioms sliceForm_comm
#print axioms slice_shift
#print axioms slice_conditions
end Cyclic.Orders.Nil.Frame
