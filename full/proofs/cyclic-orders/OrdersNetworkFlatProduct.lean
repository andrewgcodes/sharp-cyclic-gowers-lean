import OrdersNetworkFlatChoice
import OrdersTorus
import OrdersDenomFlat
import OrdersShortWindow
import OrdersDescentSample

/-! A large mixed product cube integral yields a rational space for
the marked slot, under the common dyadic scale. The period is arbitrary. -/
noncomputable section
namespace Cyclic.Orders.Nil.Flat
open MeasureTheory Finset Module
open Sharp (Torus Z eps haar rationalMass)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s d r M n : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}
open scoped Toral.FiniteFactor

abbrev productLaw (r M : ℕ) [NeZero M] := (haar r).prod (Toral.finiteHaar (ZMod M))

variable [NeZero M]

lemma mixed_bound {T : Vertex s → Torus r × ZMod M → ℂ} (hb : ∀ w x, ‖T w x‖ ≤ 1) :
    ‖Toral.mixed (productLaw r M) s T‖ ≤ 1 :=
  Toral.unit_integral (Toral.Flat.mean_unit _ hb)

theorem marked_mass (s : ℕ) (hs : 1 ≤ s) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {m r M : ℕ} [NeZero M], 2 ≤ m * 2^s →
      ∀ T : Vertex s → Torus r × ZMod M → ℂ,
      (∀ w, Measurable (T w)) → (∀ w x, ‖T w x‖ ≤ 1) →
      eps m ≤ ‖Toral.mixed (productLaw r M) s T‖ →
        ∃ W : Submodule ℚ (VecQ r), finrank ℚ W ≤ c*(m*2^s)^c ∧
          eps (c*(m*2^s)) ≤ 𝔼 y, rationalMass (fun z => T ∅ (z,y)) W := by
  obtain ⟨c,hc,H⟩ := Toral.dyadic_product s hs
  refine ⟨c,hc,?_⟩
  intro m r M _ hm T hT hb hl
  have hu : eps (m*2^s) ≤ ‖Toral.avg (productLaw r M) s (T ∅)‖ := by
    rw [eps_pow]
    exact (pow_le_pow_left₀ (eps_pos _).le hl _).trans
      (Toral.mixed_marked _ _ _ hT hb)
  obtain ⟨W,hr,hw⟩ := H hm (T ∅) (hT ∅) (hb ∅) hu
  rw [Toral.integral_finiteHaar] at hw
  exact ⟨W,hr,hw⟩

lemma mask_le (W : Submodule ℚ (VecQ r)) (f : Torus r → ℂ) (P : Prop) [Decidable P] :
    rationalMass (fun z => if P then f z else 0) W ≤ rationalMass f W := by
  by_cases h : P
  · simp [h]
  have he : rationalMass (fun _ : Torus r => 0) W = 0 := by
    simp [rationalMass,Sharp.coeff_integral]
  simp only [if_neg h,he]
  exact tsum_nonneg (fun k => sq_nonneg ‖UnitAddTorus.mFourierCoeff f k.val‖)

lemma window_bound (s M : ℕ) [NeZero M] (hs : 1 ≤ s) (F : G.Readout)
    (h : eps n ≤ ‖G.meanCube s F‖) :
    eps (2*2^s) * eps n ≤
      ‖(↑(𝔼 h : Fin s → ZMod M, 𝔼 x, if wGood h x then (1:ℝ) else 0):ℂ) * G.meanCube s F‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul ((wGood_mass s M hs).trans (le_abs_self _)) h
    (eps_pos _).le (abs_nonneg _)

#print axioms marked_mass
#print axioms window_bound
end Cyclic.Orders.Nil.Flat
end
