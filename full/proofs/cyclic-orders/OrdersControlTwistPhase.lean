import OrdersControlTwistMatrix
import OrdersDenomFrame

/-!
# Integrality of the central character and shifting a slice

A nonzero central mode detects every central lattice element by the
trivial phase. This works even if the chosen columns span a sublattice
of strictly larger index than the full exponential lattice.
-/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (Z)
open Sharp.Vertical
set_option autoImplicit false
variable {d r m : ℕ} {G : Model d} {U N : Submodule ℚ (VecQ d)}

namespace Slice

lemma phase_one {t : ℝ} (he : Gowers.e t = 1) : ∃ n : ℤ, t = n := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  rw [mul_comm _ (t:ℂ)] at hn
  have hp : 2*(Real.pi:ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact ⟨n,by exact_mod_cast mul_right_cancel₀ hp hn⟩

lemma comm_integral {x y : Vec d} (hx : integral x) (hy : integral y) :
    integral (G.comm x y) :=
  G.mul_integral (G.mul_integral hx hy) (G.inv_integral (G.mul_integral hy hx))

def sample (u : Columns G U m) (f : G.Readout) (q : Vec d) (t : Vec m) :=
  f (G.project (G.mul q (G.exp (extendQ u.φ t))))

lemma sample_continuous (u : Columns G U m) (f : G.Readout) (q : Vec d) :
    Continuous (sample u f q) :=
  f.continuous.comp (G.project_continuous.comp (G.continuous_mul.comp
    (continuous_const.prodMk (G.smooth_exp.continuous.comp
      (extendQ u.φ).continuous_of_finiteDimensional))))

lemma sample_bound (u : Columns G U m) (f : G.Readout) (q : Vec d) :
    ∃ C : ℝ, ∀ t, ‖sample u f q t‖ ≤ C :=
  ⟨‖f‖,fun _ => f.norm_coe_le_norm _⟩

end Slice
namespace Frame
variable (A : Frame G N r) (χ : Z r) (F : G.Readout)

lemma central_integer (hne : ∃ z, A.mode F χ z ≠ 0) {v : Vec d}
    (hv : G.log v ∈ realSpace N) (hi : integral v) :
    ∃ n : ℤ, A.βReal χ (G.log v) = n := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨x,rfl⟩ := G.project_surjective z
  have hc : G.mul x v = G.mul v x := by simpa only [G.exp_log] using A.central x _ hv
  have h := A.mode_shift F χ hv (G.project x)
  rw [G.leftAction_project,← hc,← G.project_eq.mpr (G.equiv_mul hi x)] at h
  exact Slice.phase_one (mul_right_cancel₀ hz (h.symm.trans (one_mul _).symm))

/-- Convert a right lattice step plus a central error into a scalar
factor. The starting point is arbitrary. -/
lemma column_phase (q x y z : Vec d) (hz : z ∈ realSpace N)
    (he : G.mul (G.exp x) (G.exp y) = G.mul (G.exp (x+y)) (G.exp z))
    (hi : integral (G.exp y)) :
    A.mode F χ (G.project (G.mul q (G.exp (x+y)))) =
      Gowers.e (-A.βReal χ z) * A.mode F χ (G.project (G.mul q (G.exp x))) := by
  have hn : -z ∈ realSpace N := (realSpace N).neg_mem hz
  have h := A.mode_exp F χ hn (G.project (G.mul q (G.exp x)))
  rw [map_neg,G.leftAction_project,← A.central _ _ hn] at h
  rw [← h]
  apply congrArg (A.mode F χ)
  apply G.project_eq.mpr
  apply Model.EquivMod.symm
  refine Model.equiv_iff.mpr ⟨G.exp y,hi,?_⟩
  rw [G.assoc,← A.central _ _ hn,← G.assoc,G.assoc q,he,← G.assoc q,
    G.assoc,G.exp_neg,G.mul_inv,G.mul_zero]

#print axioms central_integer
#print axioms column_phase
end Frame
end Cyclic.Orders.Nil
