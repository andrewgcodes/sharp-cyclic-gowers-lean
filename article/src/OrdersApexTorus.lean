import OrdersGoals
import OrdersTorus

/-! At a selection involving j directions, the graph condition is an
exact (j+1)-cube. Recording j separately from the correlation constant
keeps the largest of these exponents through the projection tower. -/
noncomputable section
namespace Cyclic.Orders.Toral
open Sharp MeasureTheory Module UnitAddTorus Finset
open scoped Classical FiniteFactor
set_option autoImplicit false

theorem pick_cut_exact (j : ℕ) (hp : Goal.ExactSparse (j+1)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ i : Torus t →+ X, Measurable i → ∀ F : Args j X → X → ℂ, Family F →
        eps n ≤ squares m i F →
        ∃ (u : ℕ) (K : Primitive t u), t-u ≤ C*n^j ∧ eps (C*n) ≤ score m (i.comp K.torus) F := by
  obtain ⟨c,hc,hrank⟩ := hp
  let u := Mixed.loss j
  let b := c*u
  let C := c*(u*6)^j + (2*(3*b+1)+2)
  have hu : 1 ≤ u := Mixed.loss_pos j
  have hb : 1 ≤ b := Nat.mul_pos hc hu
  refine ⟨C,by unfold C; omega,?_⟩
  intro n t hn X _ _ _ _ m _ _ hs i hi F hF hsq
  obtain ⟨E,γ,he,hγ,hfin,hlarge,hsel⟩ := Family.select m i hi hF hn hsq
  obtain ⟨A,hA,ha,v,w,hd,hW⟩ := GridTest.sample_event m hs E γ he hγ hfin hlarge (by omega) hb
  let P := fun a => E (chunk v w a)
  let g := fun a => γ (chunk v w a)
  obtain ⟨T,hT,hM,hv⟩ := GridTest.realize m i hi F v w P g hF hd
    (fun a => hsel (chunk v w a))
  have hn' : 2 ≤ u*(3*(2*n)) := le_trans (by omega : 2 ≤ 3*(2*n)) (Nat.le_mul_of_pos_left _ hu)
  obtain ⟨S,hE,hS,hq⟩ := hrank hn' P (rat ∘ g)
    (Mixed.exact_cubes j P g (fun _ => 1) T (by simp) hT hM hv)
  let W := (univ.filter S).image g
  have hr : rank W ≤ C*n^j := by
    refine (Mixed.rank_image g S hq).trans ?_
    rw [Nat.add_sub_cancel,show u*(3*(2*n)) = u*6*n by ring,mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hcub : eps (b*(3*(2*n))) ≤ Cube.pr (fun a => P a ∧ g a ∈ W) := by
    unfold b
    rw [mul_assoc c]
    refine hS.trans (Cube.pr_mono fun a ha => ?_)
    exact ⟨hE a ha,mem_image_of_mem g (mem_filter.mpr ⟨mem_univ a,ha⟩)⟩
  obtain ⟨s,K,hK,hs'⟩ := Cut.project_rows m i hi hF W
  refine ⟨s,K,hK.trans hr,?_⟩
  exact (Cut.anti (Nat.mul_le_mul_right n (Nat.le_add_left _ _))).trans
    ((Family.from_labels m i hi hF he hγ hsel W (hW W hcub)).trans hs')

theorem project_tower_exact (j r e : ℕ) (he : ∀ k < r, j+k ≤ e)
    (hp : ∀ k < r, Goal.ExactSparse (j+k+1)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ i : Torus t →+ X, Measurable i → ∀ F : ∀ k : ℕ, Args (j+k) X → X → ℂ,
        (∀ k < r, Family (F k)) → (∀ k < r, F (k+1) = more (F k)) →
        eps n ≤ score m i (F r) →
          ∃ (u : ℕ) (K : Primitive t u), t-u ≤ C*n^e ∧
            eps (C*n) ≤ score m (i.comp K.torus) (F 0) := by
  induction r with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro n t _ X _ _ _ _ m _ _ _ i _ F _ _ h
    exact ⟨t,Primitive.id t,by omega,by rw [Cut.unchanged,one_mul];exact h⟩
  | succ r ih =>
    obtain ⟨a,ha,step⟩ := pick_cut_exact _ (hp r (by omega))
    obtain ⟨b,_,hprev⟩ := ih (fun k hk => he k (by omega)) (fun k hk => hp k (by omega))
    let C := a + b*a^e + b*a
    refine ⟨C,by unfold C;omega,?_⟩
    intro n t hn X _ _ _ _ m _ _ hs i hi F hF hnext h
    have hf := hF r (by omega)
    rw [hnext r (by omega),score_more m hi hf.meas hf.unit] at h
    obtain ⟨u,K,hK,hcut⟩ := step hn m hs i hi (F r) hf h
    have hn' : 2 ≤ a*n := hn.trans (Nat.le_mul_of_pos_left n ha)
    obtain ⟨v,J,hJ,hbase⟩ := hprev hn' m hs (i.comp K.torus)
      (hi.comp K.torus_measurable) F (fun k hk => hF k (by omega))
      (fun k hk => hnext k (by omega)) hcut
    refine ⟨v,K.comp J,?_,?_⟩
    · have hk := hK.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by omega) (he r (by omega))))
      rw [mul_pow,← Nat.mul_assoc] at hJ
      refine le_trans (show t-v ≤ t-u+(u-v) by omega) ((Nat.add_le_add hk hJ).trans ?_)
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    rw [Cut.twice]
    refine le_trans (Cut.anti ?_) hbase
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (Nat.le_add_left _ _)

theorem ordinary_exact (r : ℕ) (h : ∀ j, 1 ≤ j → j ≤ r → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, 2 ≤ n → ∀ {X : Type} [AddCommGroup X]
      [MeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] (m : Measure X)
      [IsProbabilityMeasure m] [m.IsAddLeftInvariant], Samples m →
      ∀ i : Torus t →+ X, Measurable i → ∀ f : X → ℂ, Measurable f →
        (∀ x, ‖f x‖ ≤ 1) → eps n ≤ ‖avg m (r+1) f‖ →
          ∃ (u : ℕ) (K : Primitive t u), t-u ≤ C*n^(r-1) ∧
            eps (C*n) ≤ energy m (i.comp K.torus) f := by
  obtain ⟨C,hC,hh⟩ := project_tower_exact 0 r (r-1) (fun k hk => by omega)
    (fun k hk => h _ (by omega) (by omega))
  refine ⟨C,hC,?_⟩
  intro n t hn X _ _ _ _ m _ _ hs i hi f hf hb h
  have hstart : eps n ≤ score m i (derivs (J := 0+r) f) := by
    rw [zero_add]
    exact h.trans (avg_le_score m r hi hf hb)
  obtain ⟨u,K,hK,hf'⟩ := hh hn m hs i hi (fun k => derivs (J := 0+k) f)
    (fun _ _ => derivs_family _ hf hb) (fun k _ => derivs_succ (0+k) f) hstart
  rw [score_zero] at hf'
  exact ⟨u,K,hK,hf'⟩

theorem dyadic_exact (s : ℕ) (hs : 1 ≤ s)
    (h : ∀ j, 1 ≤ j → j < s → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → ∀ f : Torus d → ℂ,
      Measurable f → (∀ x, ‖f x‖ ≤ 1) → eps n ≤ ‖avg (haar d) s f‖ →
      ∃ W : Submodule ℚ (VecQ d), finrank ℚ W ≤ C*n^(s-2) ∧ eps (C*n) ≤ rationalMass f W := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  obtain ⟨C,hc,H⟩ := ordinary_exact r (fun j hj hr => h j hj (by omega))
  refine ⟨C,hc,?_⟩
  intro n d hn f hf hb he
  obtain ⟨u,i,hi,hh⟩ := H hn (haar d) (samples_haar d) (AddMonoidHom.id (Torus d))
    measurable_id f hf hb he
  exact ⟨space i,(dim_space i).le.trans hi,hh.trans_eq (energy_mass i hf hb)⟩

theorem dyadic_product_exact (s : ℕ) (hs : 1 ≤ s)
    (h : ∀ j, 1 ≤ j → j < s → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → ∀ {B : Type} [AddCommGroup B] [Fintype B]
      [MeasurableSpace B] [MeasurableSingletonClass B] (f : Torus d × B → ℂ),
      Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      eps n ≤ ‖avg ((haar d).prod (finiteHaar B)) s f‖ →
      ∃ W : Submodule ℚ (VecQ d), finrank ℚ W ≤ C*n^(s-2) ∧
        eps (C*n) ≤ ∫ y, rationalMass (fun x => f (x,y)) W ∂finiteHaar B := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  obtain ⟨C,hc,H⟩ := ordinary_exact r (fun j hj hr => h j hj (by omega))
  refine ⟨C,hc,?_⟩
  intro n d hn B _ _ _ _ f hf hb he
  have hm : Measurable (AddMonoidHom.inl (Torus d) B) := measurable_id.prodMk measurable_const
  obtain ⟨u,i,hi,hh⟩ := H hn _ (samples_product d B) _ hm f hf hb he
  exact ⟨space i,(dim_space i).le.trans hi,hh.trans_eq (prod_mass (finiteHaar B) i hf hb)⟩

#print axioms pick_cut_exact
#print axioms project_tower_exact
#print axioms dyadic_exact
#print axioms dyadic_product_exact
end Cyclic.Orders.Toral
end
