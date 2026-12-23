import OrdersNetworkFlatSpace

/-! Project onto the invariants of a primitive subtorus of a central
frame. The test is continuous and its correlation is exactly the mean
Fourier mass on the annihilator, without a loss in the threshold. -/

noncomputable section
namespace Cyclic.Orders.Nil.Frame
open MeasureTheory Module UnitAddTorus Finset
open Cyclic.Sharp (Z Torus Primitive Ext haar steps rationalMass)
open Cyclic.Sharp.Vertical (extendQ)
open scoped Classical BigOperators ComplexConjugate Matrix
set_option autoImplicit false
variable {d r t a R : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)} {δ : ℝ}
variable (A : Frame G N r) (i : Primitive r t)

lemma primitive_continuous (i : Primitive r t) : Continuous i.torus := by
  apply ((Sharp.Vertical.torus_open t).isQuotientMap (Sharp.Vertical.torus_cont t)
    (Sharp.Vertical.torus_onto t)).continuous_iff.mpr
  simp only [Function.comp_def,i.torus_real]
  exact (Sharp.Vertical.torus_cont _).comp i.re.continuous_of_finiteDimensional

def subAction : Central G t where
  act z := A.action.act (i.torus z)
  cont := by
    change Continuous (fun p : Torus t × G.Space => A.action.act (i.torus p.1) p.2)
    exact A.action.continuous_act ((primitive_continuous i).comp continuous_fst) continuous_snd
  zero x := by rw [map_zero,A.action.zero]
  add z w x := by rw [map_add,A.action.add]
  commute z x y := A.action.commute (i.torus z) x y
  preserving z := A.action.preserving (i.torus z)

def average (F : G.Readout) := (A.subAction i).mode F 0

theorem average_eq (F : G.Readout) (x : G.Space) :
    A.average i F x = ∫ v, F (A.action.act (i.torus v) x) ∂haar t := by
  rw [average,Central.mode_apply,Sharp.coeff_integral,neg_zero,mFourier_zero]
  simp only [ContinuousMap.one_apply,one_mul]
  rfl

lemma average_fixed (F : G.Readout) (z : Sharp.Torus t) (x : G.Space) :
    A.average i F (A.action.act (i.torus z) x) = A.average i F x := by
  have h := (A.subAction i).mode_act F 0 z x
  rw [mFourier_zero,ContinuousMap.one_apply,one_mul] at h
  exact h

lemma average_average (F : G.Readout) : A.average i (A.average i F) = A.average i F := by
  apply ContinuousMap.ext
  intro x
  rw [average_eq]
  simp only [average_fixed,integral_const,probReal_univ,one_smul]

theorem average_invariant (F : G.Readout) : G.invariantBy (A.cut i) (A.average i F) := by
  intro x hx y
  rw [A.cut_real,← i.range_eq] at hx
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := hx
  have he := A.act_torus (i.re z) y
  rw [hz,G.exp_log,← i.torus_real] at he
  rw [← he,average_fixed]

theorem average_pairing (F : G.Readout) :
    ‖G.pairing F (A.average i F)‖ = ∫ x, ‖A.average i F x‖^2 ∂G.haar := by
  have h : G.pairing (A.average i F) (A.average i F) =
      G.pairing F (A.average i (A.average i F)) :=
    (A.subAction i).mode_pairing F (A.average i F) 0
  rw [average_average] at h
  rw [← h,Model.pairing]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]

theorem average_energy (F : G.Readout) :
    (∫ x, Toral.energy (haar r) i.torus (fun z => F (A.action.act z x)) ∂G.haar) =
    ‖G.pairing F (A.average i F)‖ := by
  let P := fun x => ‖A.average i F x‖^2
  have hp : Continuous P := (A.average i F).continuous.norm.pow 2
  have h : Integrable (Function.uncurry fun x z => P (A.action.act z x))
      (G.haar.prod (haar r)) :=
    (hp.comp (A.action.continuous_act continuous_snd continuous_fst)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hP (x : G.Space) (z : Torus r) : P (A.action.act z x) =
      ‖∫ v, F (A.action.act (z + i.torus v) x) ∂haar t‖^2 := by
    simp only [P,average_eq,← A.action.add,add_comm z]
  have he (z : Torus r) : (∫ x, P (A.action.act z x) ∂G.haar) = ∫ x, P x ∂G.haar := by
    exact (integral_map (A.action.preserving z).measurable.aemeasurable
      hp.aestronglyMeasurable).symm.trans (by rw [(A.action.preserving z).map_eq])
  simp only [Toral.energy,← hP]
  rw [integral_integral_swap h,average_pairing]
  simp only [he,integral_const,probReal_univ,one_smul]
  rfl

theorem capture_energy (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1)
    (hr : r-t ≤ R)
    (hδ : δ ≤ ∫ x, Toral.energy (haar r) i.torus (fun z => F (A.action.act z x)) ∂G.haar) :
    G.Capture F (finrank ℚ (VecQ d ⧸ N)+R) δ := by
  rw [A.average_energy i F] at hδ
  exact ⟨A.cut i,A.cut_ideal i,(A.cut_codim i).trans_le (Nat.add_le_add_left hr _),
    A.average i F,(A.subAction i).mode_bound F hf 0,A.average_invariant i F,hδ⟩

theorem capture_mass (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1)
    (W : Submodule ℚ (VecQ r)) (hR : finrank ℚ W ≤ R)
    (hδ : δ ≤ ∫ x, rationalMass (fun z => F (A.action.act z x)) W ∂G.haar) :
    G.Capture F (finrank ℚ (VecQ d ⧸ N)+R) δ := by
  obtain ⟨t,j,rfl⟩ := realize_space W
  rw [Toral.dim_space] at hR
  refine A.capture_energy j F hf hR (hδ.trans_eq ?_)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hm : Continuous (fun z => F (A.action.act z x)) :=
    F.continuous.comp (A.action.continuous_act continuous_id continuous_const)
  exact (Toral.energy_mass j hm.measurable (fun _ => hf _)).symm

#print axioms average_invariant
#print axioms average_energy
#print axioms capture_energy
#print axioms capture_mass
end Cyclic.Orders.Nil.Frame
end
