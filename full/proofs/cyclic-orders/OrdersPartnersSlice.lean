import OrdersPartnersSliceAverage
import OrdersDenomFrame
import OrdersShortBCH

noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Finset MeasureTheory Filter Topology Sharp.Vertical
open Sharp (Torus Ext Z)
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false

variable {d a k m r : ℕ} {G : Model d} {N U : Submodule ℚ (VecQ d)}

namespace Translate
variable (A : Frame G N r) (χ : Z r) (u : Columns G U m) (F : G.Readout)

def correction : Vec m →ₗ[ℝ] Vec d →ₗ[ℝ] ℝ :=
  (LinearMap.llcomp ℝ (Vec d) (Vec d) ℝ (A.βReal χ)).comp
    ((extendC G.bracketQ).comp (extendQ u.φ))

lemma correction_apply (x : Vec m) (y : Vec d) :
    correction A χ u x y = A.βReal χ (extendC G.bracketQ (extendQ u.φ x) y) := rfl

variable (hc : G.CentralizesSecond U)
  (hu : ∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace N)
include hc in
lemma correction_zero (x : Vec m) (y : Vec d) (hy : G.level 2 y) :
    correction A χ u x y = 0 := by
  have he := hc (G.exp (extendQ u.φ x)) (G.exp y)
    (by rw [G.log_exp]; exact u.mem_real _) ((G.exp_level _ _).mpr hy)
  have hz : extendC G.bracketQ (extendQ u.φ x) y = 0 := by
    apply G.central_bracket
    · intro w
      simp
    rw [Model.comm,he,G.mul_inv,G.log_zero]
  rw [correction_apply,hz,map_zero]

include hu in
lemma exchange (x : Vec m) (y : Vec d) :
    A.mode F χ (G.project (G.mul (G.exp (extendQ u.φ x)) y)) =
    Gowers.e (correction A χ u x (G.log y)) *
      A.mode F χ (G.project (G.mul y (G.exp (extendQ u.φ x)))) := by
  have he := G.swap_exp A.central hu (u.mem_real x) (G.log y)
  rw [G.exp_log] at he
  rw [he,← G.leftAction_project,A.mode_exp F χ
    (G.bracket_real_mem A.central hu (u.mem_real x) (G.log y)),correction_apply]

include hc hu in
theorem exchange_mix (ha : 2 < a) {q : Vertex a → Vec d} (hq : G.Cube q) :
    mix a (fun w t => A.mode F χ (G.project (G.mul (G.exp (extendQ u.φ t)) (q w)))) =
    mix a (fun w t => A.mode F χ (G.project (G.mul (q w) (G.exp (extendQ u.φ t))))) := by
  rw [mix_eq,mix_eq]
  refine integral_congr_ae (ae_of_all _ fun h => integral_congr_ae (ae_of_all _ fun x => ?_))
  have h₂ := degree_two (correction A χ u) (correction_zero A χ u hc) hq
    (Ext.rep x) (fun j => Ext.rep (h j))
  simp only [exchange A χ u F hu,Gowers.twist_mul,prod_mul_distrib,phase_cancel ha h₂,one_mul]

#print axioms exchange_mix
end Translate

/-- A single real cube furnishes a mixed slice of at least the original
size. Moving the exponentials to the right introduces a central
quadratic phase whose alternating product is exactly one. -/
theorem restrict (hk : 2 ≤ k) (A : Frame G N r) (χ : Z r) (u : Columns G U m)
    (F : G.Readout) (hc : G.CentralizesSecond U)
    (hu : ∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace N) :
    ∃ q : Vertex (k+1) → Vec d, G.Cube q ∧
      ‖G.meanCube (k+1) (A.mode F χ)‖ ≤
      ‖mix (k+1) (fun w t => A.mode F χ (G.project (G.mul (q w) (G.exp (extendQ u.φ t)))))‖ := by
  obtain ⟨q,hq,h⟩ := Translate.select_cube (k+1) G (A.mode F χ) (extendQ u.φ)
  rw [Translate.exchange_mix A χ u F hc hu (by omega) hq] at h
  exact ⟨q,hq,h⟩

#print axioms restrict

end Cyclic.Orders.Nil.Slice
end
