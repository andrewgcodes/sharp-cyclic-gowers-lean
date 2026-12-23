import OrdersGowersPureRank

/-! Restrict a twisted translation to a primitive direction. Every
translated section has the same boundary multiplier on that subspace. -/
noncomputable section
namespace Cyclic.Orders.Nil.Pure
open Sharp MeasureTheory Filter UnitAddTorus
open scoped Classical ComplexConjugate BigOperators Matrix
set_option autoImplicit false
variable {n d s : ℕ} {M : Twist.IMat d} {B : Vec d → Vec d → ℝ}
  {θ : Z d → ℂ} {f : Vec d → ℂ}


def form (i : Primitive d s) (B : Vec d → Vec d → ℝ) (x y : Vec s) :=
  B (i.re x) (i.re y)

def sectionAt (i : Primitive d s) (B : Vec d → Vec d → ℝ) (f : Vec d → ℂ)
    (a : Vec d) (x : Vec s) :=
  Twist.action B a 0 f (i.re x)

lemma section_bound (i : Primitive d s) (B : Vec d → Vec d → ℝ)
    (hb : ∀ x, ‖f x‖ ≤ 1) (a : Vec d) (x : Vec s) : ‖sectionAt i B f a x‖ ≤ 1 := by
  rw [sectionAt,Twist.norm_action]
  exact hb _

lemma row_unit (B : Vec d → Vec d → ℝ) (hb : ∀ x, ‖f x‖ ≤ 1) (a x : Torus d) :
    ‖Twist.row B f a x‖ ≤ 1 := by
  rw [Twist.row,Twist.derivative,norm_mul,norm_mul,Twist.phase_norm,one_mul,Complex.norm_conj]
  exact mul_le_one₀ (hb _) (norm_nonneg _) (hb _)

variable (h : Twist.Conditions M B θ f)
include h

theorem section_conditions (i : Primitive d s) (a : Vec d) :
    Twist.Conditions (matrix i M) (form i B) (fun z => θ (i.iz z)) (sectionAt i B f a) := by
  have hm := i.re.continuous_of_finiteDimensional.measurable
  refine ⟨h.measurable_pairing.comp ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd)),
    ?_,?_,?_,fun _ => h.norm_phase _,?_,?_,?_⟩
  · intro x y z
    rw [form,map_add,h.add_left]
    rfl
  · intro x y z
    rw [form,map_add,h.add_right]
    rfl
  · intro k x
    rw [matrix_eval]
    have hd : Twist.dot (i.dual (M *ᵥ i.iz k)) x = Twist.dot (M *ᵥ i.iz k) (i.re x) :=
      i.dual_pairing _ _
    have hi : i.re (Twist.castZ k) = Twist.castZ (i.iz k) := i.cast _
    rw [hd,h.matrix,form,form,hi]
  · have he : Measurable (fun x => B a (i.re x)) :=
      h.measurable_pairing.comp (measurable_const.prodMk hm)
    change Measurable (fun x => sectionAt i B f a x)
    simp only [sectionAt,Twist.action,Twist.dot_zero,add_zero]
    exact (Twist.e_measurable.comp he.neg).mul (h.measurable.comp (hm.add measurable_const))
  · obtain ⟨C,hC⟩ := h.bounded
    exact ⟨C,fun x => by rw [sectionAt,Twist.norm_action]; exact hC _⟩
  · intro x k
    have hi : i.re (Twist.castZ k) = Twist.castZ (i.iz k) := i.cast _
    rw [sectionAt,map_add,hi,h.preserves,form,hi]
    rfl

lemma row_delta (a y x : Torus d) :
    Gowers.delta y (Twist.row B f a) x =
      Gowers.e (B (Ext.rep a) (Ext.rep y)) *
        conj (Gowers.delta (Ext.rep y) (Gowers.delta (Ext.rep a) f) (Ext.rep x)) := by
  have he := congrArg conj (h.row_diff a y (Ext.rep x))
  simp only [Ext.torus_rep,map_mul,Complex.conj_conj,Gowers.e_neg] at he
  exact he

theorem row_swap (a y : Torus d) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, Gowers.delta y (Twist.row B f a) x =
      c * Gowers.delta a (Twist.row B f y) x := by
  let A := Gowers.e (B (Ext.rep a) (Ext.rep y))
  let Y := Gowers.e (B (Ext.rep y) (Ext.rep a))
  refine ⟨A * conj Y, ?_,fun x => ?_⟩
  · rw [norm_mul,Complex.norm_conj,Twist.phase_norm,Twist.phase_norm,one_mul]
  have hc : Gowers.delta (Ext.rep a) (Gowers.delta (Ext.rep y) f) (Ext.rep x) =
      Gowers.delta (Ext.rep y) (Gowers.delta (Ext.rep a) f) (Ext.rep x) := by
    simp only [Gowers.delta,map_mul,Complex.conj_conj,add_right_comm (Ext.rep x) (Ext.rep a)]
    ring
  rw [row_delta h,row_delta h,hc,← mul_assoc,mul_assoc A (conj Y),Twist.unit_cancel
    (show ‖Y‖ = 1 from Twist.phase_norm _),mul_one]

#print axioms section_conditions
#print axioms row_swap

end Cyclic.Orders.Nil.Pure
end
