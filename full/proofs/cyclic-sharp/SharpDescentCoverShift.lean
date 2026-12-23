import SharpDescentCoverDefs

/-! Automorphy on the full cover, including at zeros of a fixed Fourier
coefficient. A witness for each individual mode permits cancellation
independently of the input readout. -/
noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord Finset
open Cyclic.Sharp.Star (Param)
open scoped Matrix ComplexConjugate
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (χ : Z (count G 3))

lemma shift_lift (u : Cover G) (n : Z (count G 1)) :
    Ext.lift (M G χ) (u + shiftVector G χ n) = Ext.lift (M G χ) u :=
  Ext.lift_shift (M G χ) u.1 u.2 n

lemma restore (u : Cover G) :
    Ext.sectionRep (Ext.lift (M G χ) u) + shiftVector G χ (Ext.floorTuple u.1) = u := by
  rcases u with ⟨a,l⟩
  apply Prod.ext
  · funext i
    simp only [Ext.sectionRep,Ext.lift_base,Prod.fst_add,Pi.add_apply,Ext.rep_torus,
      shiftVector,realZ,sub_add_cancel]
  · simp only [Ext.sectionRep,Ext.lift_label,Prod.snd_add,shiftVector,sub_add_cancel]

lemma raw_shift (f : G.Space → ℂ) (u : Cover G) (n : Z (count G 1)) :
    rawMode G f χ (u + shiftVector G χ n) = Gowers.e (modePhase G χ n u) * rawMode G f χ u :=
  mode_shift G f u.1 u.2 χ n

lemma raw_cell (f : G.Space → ℂ) (u : Cover G) :
    rawMode G f χ u = adjustment G χ u * cellMode G f χ (Ext.lift (M G χ) u) := by
  have h := raw_shift G χ f (Ext.sectionRep (Ext.lift (M G χ) u)) (Ext.floorTuple u.1)
  rw [restore] at h
  exact h

theorem adjustment_shift (u : Cover G) (n : Z (count G 1)) :
    adjustment G χ (u + shiftVector G χ n) =
      Gowers.e (modePhase G χ n u) * adjustment G χ u := by
  let y := Ext.lift (M G χ) u
  obtain ⟨f,hf⟩ := mode_witness G (Ext.rep y.base) y.label χ
  have h : cellMode G f χ (Ext.lift (M G χ) u) = 1 := hf
  have he := raw_shift G χ f u n
  rw [raw_cell,raw_cell G χ f u,shift_lift,h,mul_one,mul_one] at he
  exact he

lemma adjustment_norm (u : Cover G) : ‖adjustment G χ u‖ = 1 :=
  Twist.phase_norm _

lemma phase_horizontal_continuous (n : Z (count G 1)) (l : Z (count G 2)) :
    Continuous (fun a => modePhase G χ n (a,l)) := by
  have hc : Continuous (fun a => G.mul (s G a) (s G (realZ n))) :=
    G.continuous_mul.comp ((lift G 1).continuous_of_finiteDimensional.prodMk continuous_const)
  have hu := ((part G 2).continuous_of_finiteDimensional.comp hc).neg
  have hv := ((part G 3).continuous_of_finiteDimensional.comp hc).neg
  exact ((pairing (l + M G χ *ᵥ n)).continuous_of_finiteDimensional.comp hu).add
    ((pairing χ).continuous_of_finiteDimensional.comp hv)

lemma phase_measurable :
    Measurable (fun p : Cover G × Z (count G 1) => modePhase G χ p.2 p.1) := by
  apply measurable_from_prod_countable_left
  intro n
  apply measurable_from_prod_countable_left
  intro l
  exact (phase_horizontal_continuous G χ n l).measurable

theorem adjustment_measurable : Measurable (adjustment G χ) := by
  have he : Continuous Gowers.e := by unfold Gowers.e; fun_prop
  have h₁ : Measurable (fun u : Cover G => Ext.sectionRep (Ext.lift (M G χ) u)) :=
    (Ext.measurable_sectionRep (M G χ)).comp (Ext.measurable_lift (M G χ))
  have h₂ : Measurable (fun u : Cover G => Ext.floorTuple u.1) :=
    (Ext.measurable_floorTuple (count G 1)).comp measurable_fst
  have h := (phase_measurable G χ).comp (h₁.prodMk h₂)
  exact he.measurable.comp h

lemma lift_vertex (z : Param (Extension G χ)) (w : Vtx) :
    Ext.lift (M G χ) (Gowers.vertex (fun i => Ext.sectionRep (Reflect.dirs z i))
      (Ext.sectionRep z.1) w) = Reflect.vertex z w := by
  simp only [Reflect.vertex,Gowers.vertex,map_add,map_sum,Ext.lift_sectionRep]

lemma coverCube_eq (f : G.Space → ℂ) (z : Param (Extension G χ)) :
    coverCube G f χ z =
      Reflect.integrand (coverPhase G χ) (Reflect.same (cellMode G f χ)) z := by
  simp only [coverCube,Reflect.integrand,coverPhase,Gowers.cube,Reflect.same,
    raw_cell G χ f,lift_vertex,Gowers.twist_mul,prod_mul_distrib,Reflect.vertex]

lemma cellMode_norm (f : G.Space → ℂ) (x : Extension G χ) :
    ‖cellMode G f χ x‖ = modeNorm G f χ x := rfl

theorem coverCube_norm (f : G.Space → ℂ) (z : Param (Extension G χ)) :
    ‖coverCube G f χ z‖ = ∏ w, modeNorm G f χ (Reflect.vertex z w) := by
  rw [coverCube_eq,Reflect.integrand,norm_mul]
  have hu : ‖coverPhase G χ z‖ = 1 := by
    simp only [coverPhase,Gowers.cube,Reflect.same,norm_prod,Gowers.norm_twist,
      adjustment_norm,prod_const_one]
  simp only [hu,one_mul,Gowers.cube,norm_prod,Gowers.norm_twist,Reflect.same,
    cellMode_norm,Reflect.vertex]

#print axioms adjustment_shift
#print axioms adjustment_measurable
#print axioms coverCube_norm

end Cyclic.Sharp.Vertical
