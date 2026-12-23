import OrdersApexTorus
import OrdersNetworkFlatSampling

/-! The flat-factor cut lies inside the original central subspace,
so the other layer estimates survive this last codimension charge. -/
noncomputable section
namespace Cyclic.Orders.Nil.Flat
open MeasureTheory Finset Module
open Sharp (Torus Z eps haar rationalMass)
open scoped Classical BigOperators Toral.FiniteFactor
set_option autoImplicit false

theorem marked_mass_exact (s : ℕ) (hs : 1 ≤ s)
    (h : ∀ j, 1 ≤ j → j < s → Goal.ExactSparse j) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {m r M : ℕ} [NeZero M], 2 ≤ m * 2^s →
      ∀ T : Vertex s → Torus r × ZMod M → ℂ,
      (∀ w, Measurable (T w)) → (∀ w x, ‖T w x‖ ≤ 1) →
      eps m ≤ ‖Toral.mixed (productLaw r M) s T‖ →
        ∃ W : Submodule ℚ (VecQ r), finrank ℚ W ≤ c*(m*2^s)^(s-2) ∧
          eps (c*(m*2^s)) ≤ 𝔼 y, rationalMass (fun z => T ∅ (z,y)) W := by
  obtain ⟨c,hc,H⟩ := Toral.dyadic_product_exact s hs h
  refine ⟨c,hc,?_⟩
  intro m r M _ hm T hT hb hl
  have hu : eps (m*2^s) ≤ ‖Toral.avg (productLaw r M) s (T ∅)‖ := by
    rw [eps_pow]
    exact (pow_le_pow_left₀ (eps_pos _).le hl _).trans
      (Toral.mixed_marked _ _ _ hT hb)
  obtain ⟨W,hr,hw⟩ := H hm (T ∅) (hT ∅) (hb ∅) hu
  rw [Toral.integral_finiteHaar] at hw
  exact ⟨W,hr,hw⟩

theorem capture_exact (s : ℕ) (hs : 1 ≤ s)
    (h : ∀ j, 1 ≤ j → j < s → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d r : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}
      (_A : Frame G N r) (F : G.Readout), 2 ≤ n → (∀ x, ‖F x‖ ≤ 1) →
      eps n ≤ ‖G.meanCube s F‖ →
      ∃ W ≤ N, G.ideal W ∧ finrank ℚ (VecQ d ⧸ W) ≤ finrank ℚ (VecQ d ⧸ N)+C*n^(s-2) ∧
        ∃ A : G.Readout, (∀ x, ‖A x‖ ≤ 1) ∧ G.invariantBy W A ∧ eps (C*n) ≤ ‖G.pairing F A‖ := by
  obtain ⟨c,hc,H⟩ := marked_mass_exact s hs h
  obtain ⟨b,a,ha,sc⟩ := choose_scale s c hc
  let C := a + c*(b*2^s)^(s-2)
  have hC : a ≤ C := Nat.le_add_right _ _
  refine ⟨C,ha.trans hC,?_⟩
  intro n d r G N A F hn hf he
  obtain ⟨hm,hw,_,hδ⟩ := sc n hn
  obtain ⟨M,hM,p,q,hq,hsam⟩ := sampler A F s hf (eps_pos (a*n)) (eps_pos (b*n)).le
    (fun M _ p => by
      change _ < ‖∫ q, Toral.mixed ((haar r).prod (Toral.finiteHaar (ZMod M)))
        s (test A F p q) ∂G.haarCubes s‖
      rw [integral_mixed s M A F p hf]
      exact hw.trans_le (window_bound s M hs F he))
  obtain ⟨W,hW,hcap⟩ := H hm (test A F p q (M := M)) (test_measurable A F p q)
    (test_bound A F p q hf) hq
  have hr : finrank ℚ W ≤ C*n^(s-2) := by
    refine hW.trans ?_
    rw [show b*n*2^s = b*2^s*n by ring,mul_pow,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hmass : eps (a*n) ≤ totalMass A F W :=
    le_of_add_le_add_right ((hδ.trans hcap).trans (hsam W))
  obtain ⟨t,j,rfl⟩ := Frame.realize_space W
  rw [Toral.dim_space] at hr
  refine ⟨A.cut j,A.cut_le j,A.cut_ideal j,(A.cut_codim j).trans_le (Nat.add_le_add_left hr _),
    A.average j F,(A.subAction j).mode_bound F hf 0,A.average_invariant j F,?_⟩
  rw [← A.average_energy j F]
  refine ((eps_le (Nat.mul_le_mul_right n hC)).trans hmass).trans_eq ?_
  unfold totalMass
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hcont : Continuous (fun z => F (A.action.act z x)) :=
    F.continuous.comp (A.action.continuous_act continuous_id continuous_const)
  exact (Toral.energy_mass j hcont.measurable (fun _ => hf _)).symm

#print axioms marked_mass_exact
#print axioms capture_exact
end Cyclic.Orders.Nil.Flat
end
