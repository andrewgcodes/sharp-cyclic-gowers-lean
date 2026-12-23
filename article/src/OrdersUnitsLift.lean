import OrdersUnitsExtension

/-! Lift logarithmic coordinates by a filtration-preserving linear
section. This also gives a section on each filtered group layer.
The integer curve is lifted before imposing the new period. -/
noncomputable section
namespace Cyclic.Orders.Nil.Units.Cover
open Sharp.Vertical
set_option autoImplicit false
variable {d e : ℕ} {U : Model e} {G : Model d} (P : Cover U G)

def col (i : Fin d) : Vec e := (P.lift i).choose

theorem col_mem (i : Fin d) : P.col i ∈ realSpace P.S := (P.lift i).choose_spec.1
theorem col_level (i : Fin d) : U.level (G.w i) (P.col i) := (P.lift i).choose_spec.2.1
theorem col_map (i : Fin d) : extendQ P.q (P.col i) = axis i 1 := (P.lift i).choose_spec.2.2

def sectionLog (x : Vec d) : Vec e := ∑ i, x i • P.col i
def sectionMap (x : Vec d) : Vec e := U.exp (P.sectionLog (G.log x))

theorem section_mem (x : Vec d) : P.Inside (P.sectionMap x) := by
  rw [Inside,sectionMap,U.log_exp]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (P.col_mem i)

theorem section_level {n : ℕ} {x : Vec d} (hx : G.level n x) : U.level n (P.sectionMap x) := by
  rw [sectionMap,U.exp_level]
  intro j hj
  rw [sectionLog,Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : G.w i < n
  · rw [(G.log_level _ n).mpr hx i h,zero_smul,Pi.zero_apply]
  rw [Pi.smul_apply,P.col_level i j (by omega),smul_zero]

@[simp] theorem section_map (x : Vec d) : P.map (P.sectionMap x) = x := by
  simp only [map,sectionMap,U.log_exp,sectionLog,map_sum,map_smul,P.col_map,
    unit_expansion,G.exp_log]

theorem section_graded {X : Type} (D : Grading X) {p : X → Vec d}
    (hp : ∀ i, D.deg (G.w i) (fun x => p x i)) :
    ∀ j, D.deg (U.w j) (fun x => P.sectionMap (p x) j) := by
  apply PolynomialOps.model_exp D (G := U) (p := fun x => P.sectionLog (G.log (p x)))
  intro j
  simp only [sectionLog,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply D.sum (f := fun i x => G.log (p x) i * P.col i j)
  intro i _
  by_cases h : U.w j < G.w i
  · simp only [P.col_level i j h,mul_zero]
    exact D.const 0
  simp only [mul_comm _ (P.col i j)]
  exact D.scale _ (D.mono (le_of_not_gt h) (PolynomialOps.model_log D (G := G) (p := p) hp i))

theorem lift_curve {u : ℤ → Vec d} (hu : G.Curve u) :
    U.Curve (fun t => P.sectionMap (u t)) :=
  P.section_graded curveGrading (p := u) hu

include P in
theorem lift_decoder {L : ℝ} (hL : 0 ≤ L) {F} (hF : G.Decoder 1 L F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ A, U.Decoder 1 B A ∧
      ∀ {u : ℤ → Vec d}, G.Curve u → ∃ w, U.Curve w ∧ ∀ t, A (w t) = F (u t) := by
  obtain ⟨B,hB,h⟩ := P.extend L hL
  obtain ⟨A,hA,he⟩ := h F hF
  refine ⟨B,hB,A,hA,fun {u} hu => ⟨_,P.lift_curve hu,fun t => ?_⟩⟩
  rw [he _ (P.section_mem _),P.section_map]

#print axioms section_level
#print axioms section_graded
#print axioms lift_decoder
end Cyclic.Orders.Nil.Units.Cover
end
