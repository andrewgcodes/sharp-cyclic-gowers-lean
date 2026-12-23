import OrdersApexTorus
import OrdersFourier

/-! The dimension exponent e, its coefficient A, and the exponent C
in the correlation are independent. The loss of 2048 covers the
passage between cyclic and prime orders. -/
noncomputable section
namespace Cyclic.Orders
open Sharp MeasureTheory Module Toral
open scoped Classical Toral.FiniteFactor
set_option autoImplicit false

theorem scale_exact (A C q e : ℕ) (hC : 1 ≤ C) (hq : 1 ≤ q) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ n : ℕ, 2 ≤ n ∧ eps n ≤ (δ/2048)^q ∧
        ((A*n^e:ℕ):ℝ) ≤ b * Real.logb 2 (2/δ)^e ∧ (δ/2)^b ≤ eps (C*n) := by
  let b := A*(13*q)^e + 13*q*C
  have hb : 13*q*C ≤ b := Nat.le_add_left _ _
  refine ⟨b,(show 0 < 13*q*C by positivity).trans_le hb,?_⟩
  intro δ hδ hu
  obtain ⟨ht,m,hm,hle,hd,hs⟩ := Control.Period.choose_scale hδ hu
  have hstep : eps (m+1) = 1/(2:ℝ)^m/2 := by rw [eps,pow_succ,div_div]
  refine ⟨(m+1)*q,Nat.le_trans (by omega : 2 ≤ m+1) (Nat.le_mul_of_pos_right _ hq),?_,?_,?_⟩
  · rw [eps_pow]
    exact pow_le_pow_left₀ (eps_pos _).le (by rw [hstep]; linarith) q
  · have hn : (((m+1)*q:ℕ):ℝ) ≤ (13*q) * Real.logb 2 (2/δ) := by
      push_cast
      have hm' : (m:ℝ)+1 ≤ 13 * Real.logb 2 (2/δ) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) q)]
    rw [Nat.cast_mul,Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn e) (Nat.cast_nonneg _)).trans
    rw [mul_pow,← mul_assoc]
    have ha : (A:ℝ)*(13*q)^e ≤ b := by
      exact_mod_cast (show A*(13*q)^e ≤ b from Nat.le_add_right _ _)
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans ht) _)
  · have he : (δ/2)^13 ≤ eps (m+1) := by
      rw [hstep,show 13 = 12+1 from rfl,pow_succ]
      exact (mul_le_mul hs (show δ/2 ≤ 1/2 by linarith) (by positivity) (by positivity)).trans_eq
        (by ring)
    refine (pow_le_pow_of_le_one (by positivity : 0 ≤ δ/2) (by linarith) hb).trans ?_
    rw [pow_mul,pow_mul,Nat.mul_comm C,eps_pow,eps_pow]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he q) C

theorem scale_cube_exact (C q e : ℕ) (hC : 1 ≤ C) (hq : 1 ≤ q) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ n : ℕ, 2 ≤ n ∧ eps n ≤ δ^q ∧
        ((C*n^e:ℕ):ℝ) ≤ b * Real.logb 2 (2/δ)^e ∧ (δ/2)^b ≤ eps (C*n) := by
  obtain ⟨b,hb,H⟩ := scale_exact C C q e hC hq
  refine ⟨b,hb,fun δ hδ hu => ?_⟩
  obtain ⟨n,hn,he,h⟩ := H δ hδ hu
  exact ⟨n,hn,he.trans (pow_le_pow_left₀ (by positivity) (div_le_self hδ.le (by norm_num)) _),h⟩

theorem torus_rank_exact (s : ℕ) (hs : 1 ≤ s)
    (hsparse : ∀ j, 1 ≤ j → j < s → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : Torus d → ℂ, AEStronglyMeasurable f (haar d) →
      (∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) → δ ≤ torusU s f →
      ∃ W : Submodule ℚ (VecQ d), (finrank ℚ W:ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        (δ/2)^C ≤ rationalMass f W := by
  obtain ⟨a,ha,H⟩ := dyadic_exact s hs hsparse
  obtain ⟨C,hC,h⟩ := scale_cube_exact a (2^s) (s-2) ha (Nat.one_le_iff_ne_zero.mpr (by positivity))
  refine ⟨C,hC,?_⟩
  intro d δ hδ hd f hm hb hu
  obtain ⟨n,hn,hl,hr,hp⟩ := h δ hδ hd
  obtain ⟨g,hg,hb',he⟩ := unit_representative hm hb
  obtain ⟨he₁,he₂⟩ := Assembly.ae_same he s
  rw [he₁] at hu
  have hf : eps n ≤ ‖avg (haar d) s g‖ :=
    hl.trans ((pow_le_pow_left₀ hδ.le hu (2^s)).trans_eq (Assembly.power_haar _ _))
  obtain ⟨W,h₁,h₂⟩ := H hn g hg hb' hf
  refine ⟨W,(Nat.cast_le.mpr h₁).trans hr,?_⟩
  unfold rationalMass
  rw [he₂]
  exact hp.trans h₂

theorem torus_product_exact (s : ℕ) (hs : 1 ≤ s)
    (hsparse : ∀ j, 1 ≤ j → j < s → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} {B : Type} [AddCommGroup B] [Fintype B]
      [MeasurableSpace B] [MeasurableSingletonClass B] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : Torus d × B → ℂ, AEStronglyMeasurable f ((haar d).prod (finiteHaar B)) →
      (∀ᵐ x ∂(haar d).prod (finiteHaar B), ‖f x‖ ≤ 1) →
      δ^(2^s:ℕ) ≤ ‖avg ((haar d).prod (finiteHaar B)) s f‖ →
      ∃ W : Submodule ℚ (VecQ d), (finrank ℚ W:ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        (δ/2)^C ≤ ∫ y, rationalMass (fun x => f (x,y)) W ∂finiteHaar B := by
  obtain ⟨a,ha,H⟩ := dyadic_product_exact s hs hsparse
  obtain ⟨C,hC,h⟩ := scale_cube_exact a (2^s) (s-2) ha (Nat.one_le_iff_ne_zero.mpr (by positivity))
  refine ⟨C,hC,?_⟩
  intro d B _ _ _ _ δ hδ hd f hm hb hu
  obtain ⟨n,hn,hl,hr,hp⟩ := h δ hδ hd
  obtain ⟨g,hg,hb',he⟩ := unit_representative hm hb
  rw [avg_congr _ _ he] at hu
  obtain ⟨W,h₁,h₂⟩ := H hn g hg hb' (hl.trans hu)
  refine ⟨W,(Nat.cast_le.mpr h₁).trans hr,(hp.trans h₂).trans_eq ?_⟩
  have hs' : (fun x : B × Torus d => f x.swap) =ᵐ[(finiteHaar B).prod (haar d)]
      fun x => g x.swap :=
    (Measure.measurePreserving_swap (μ := finiteHaar B) (ν := haar d)).quasiMeasurePreserving.ae he
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hs'] with y hy
  have hfg : (fun x => f (x,y)) =ᵐ[haar d] fun x => g (x,y) := hy
  unfold rationalMass
  rw [(Assembly.ae_same hfg s).2]

theorem haar_tests_exact (k : ℕ) (hH : Goal.ExactHaar k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Nil.Model d), G.step = k →
      ∀ (F : G.Readout), (∀ x, ‖F x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      δ^(2^(k+1):ℕ) ≤ ‖G.meanCube (k+1) F‖ →
      ∃ W : Submodule ℚ (VecQ d), G.ideal W ∧
        (finrank ℚ (VecQ d ⧸ W) : ℝ) ≤ C * Real.logb 2 (2/δ)^(k-1) ∧
        ∃ A : G.Readout, (∀ x, ‖A x‖ ≤ 1) ∧ G.invariantBy W A ∧
          (δ/2)^C ≤ ‖G.pairing F A‖ := by
  obtain ⟨a,ha,H⟩ := hH
  obtain ⟨C,hC,h⟩ := scale_cube_exact a (2^(k+1)) (k-1) ha (Nat.succ_le_of_lt (by positivity))
  refine ⟨C,hC,?_⟩
  intro d G hs F hf δ hδ hu hm
  obtain ⟨n,hn,he,hd,hb⟩ := h δ hδ hu
  obtain ⟨W,hW,hw,A,hA,hi,hp⟩ := H hn G hs F hf (he.trans hm)
  exact ⟨W,hW,(Nat.cast_le.mpr hw).trans hd,A,hA,hi,hb.trans hp⟩

#print axioms scale_exact
#print axioms torus_rank_exact
#print axioms torus_product_exact
#print axioms haar_tests_exact
end Cyclic.Orders
end
