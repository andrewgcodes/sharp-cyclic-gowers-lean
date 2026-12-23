import OrdersShortFlagObsOps
import OrdersControlTransferChar
import OrdersFibreExactFourCenter

/-! Ordinary Bohr control gives an observation with one circle per
frequency. Chain length bounds the centered displacement in turns. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {p k d n : ℕ}

namespace OrbitCircle
abbrev model : Nil.Model 1 := Nil.Transfer.circle 2 (by decide)

def line (u : ZMod p) (m : ℤ) : Nil.Vec 1 := fun _ => (m:ℝ)*center u

lemma curve (u : ZMod p) : model.Curve (line u) := by
  intro i
  refine ⟨Polynomial.X * Polynomial.C (center u),?_,fun _ => by simp only [line,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]⟩
  change Polynomial.natDegree _ ≤ 1
  exact Polynomial.natDegree_mul_le.trans (by simp)

lemma chain {x y : Nil.Vec 1} {r : ℝ} (h : model.Chain (fun _ => True) x y r) :
    |y 0 - x 0| ≤ r := by
  induction h with
  | refl => simp
  | @step y r _ b _ ih =>
    change |b 0 + y 0 - x 0| ≤ _
    rw [add_sub_assoc,add_comm (b 0)]
    exact (abs_add_le _ _).trans (add_le_add ih (norm_le_pi_norm b 0))
  | @back y r _ b _ ih =>
    have hi : model.inv b = -b := model.inv_unique (add_neg_cancel _)
    rw [hi]
    change |-b 0 + y 0 - x 0| ≤ _
    rw [add_sub_assoc,add_comm (-b 0)]
    exact (abs_add_le _ _).trans (add_le_add ih (by rw [abs_neg];exact norm_le_pi_norm b 0))

lemma circle_line [NeZero p] (u x : ZMod p) :
    ZMod.toAddCircle (u*x) = (line u x.val 0 : UnitAddCircle) := by
  rw [mul_comm u x,← ZMod.natCast_zmod_val x,← nsmul_eq_mul,map_nsmul]
  simp only [line,Int.cast_natCast,ZMod.val_natCast_of_lt (ZMod.val_lt x),
    ← nsmul_eq_mul,AddCircle.coe_nsmul,center_circle]

lemma center_le (u x y : ZMod p) :
    |center (u*(y-x))| ≤ model.dist (line u x.val) (line u y.val) := by
  by_cases hp : p = 0
  · subst p
    simpa [center] using model.dist_nonneg (line u x.val) (line u y.val)
  let _ : NeZero p := ⟨hp⟩
  apply le_csInf (model.costs_nonempty _ _)
  rintro r ⟨z,hz,he⟩
  refine le_trans ?_ (chain hz)
  by_cases hs : |z 0 - line u x.val 0| < 1/2
  · refine le_of_eq (congrArg abs (center_unique ?_ hs))
    obtain ⟨v,hv,hv'⟩ := Nil.Model.equiv_iff.mp he
    obtain ⟨m,hm⟩ := hv 0
    have hh : line u y.val 0 = z 0 + (m:ℝ) := by
      rw [← hv'];change z 0 + v 0 = _;rw [hm]
    have hz' : ((m:ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨m,by rw [zsmul_eq_mul,mul_one]⟩
    rw [mul_sub,map_sub,circle_line,circle_line,hh,AddCircle.coe_sub,AddCircle.coe_add,hz',add_zero]
  exact (center_bound _).trans (le_of_not_gt hs)

end OrbitCircle

theorem observe_bohr (U : Fin d → ZMod p) (hk : 1 ≤ k) {g : ZMod p → ℂ}
    (h : ∀ x y δ, 0 ≤ δ → Bohr U δ (y-x) → ‖g x - g y‖ ≤ (2:ℝ)^n*δ) :
    Observation k 1 d n g := by
  intro a
  obtain ⟨hr,hp⟩ := Nil.Transfer.circle_heights (s := 2) (by decide)
  refine ⟨d,le_rfl,fun _ => 1,fun _ => OrbitCircle.model,fun i => OrbitCircle.line (U i),
    fun i => ⟨le_rfl,hk,hp,hr,OrbitCircle.curve _⟩,?_⟩
  intro x y δ hδ hxy
  apply h _ _ _ hδ
  rw [add_sub_add_right_eq_sub]
  exact fun i => (OrbitCircle.center_le _ _ _).trans (hxy i)

#print axioms observe_bohr
end Cyclic.Orders.Flag
end
