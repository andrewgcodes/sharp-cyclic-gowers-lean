import OrdersLayersDefs
import OrdersBracketCost
import OrdersDescentProjection

/-!
# Sharp layer profiles on the intrinsic measurable Haar factor

One dyadic scale pays for every layer, the joint bracket decomposition,
and the loss in approximation. The subspace witnessing all these bounds
is kept when passing to the physical kernel and its conditional mean.
-/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory Module
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n l B : ℕ} {D : ℕ → ℕ} {G : Model d} {f : G.Space → ℂ} {η : ℝ}

private theorem approximate_exact (h : HaarAtExact k (n+1) D B (eps l)) (hs : G.step = k)
    (hf : AEStronglyMeasurable f G.haar) (hb : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1)
    (he : eps n ≤ ‖G.meanCube (k+1) f‖) : G.CaptureExact f D B (eps (l+1)) := by
  let τ := min (eps (n+1) / (2:ℝ)^(k+1)) (eps (l+1))
  have hτ : 0 < τ := lt_min (div_pos (eps_pos _) (by positivity)) (eps_pos _)
  obtain ⟨F,hF,hd,hu⟩ := G.approx_meanCube (k+1) hf hb hτ
  have h₁ : eps (n+1) ≤ ‖G.meanCube (k+1) F‖ := by
    have ha := hu.trans ((le_div_iff₀' (by positivity)).mp (min_le_left _ _))
    have hs' : eps (n+1) = eps n/2 := by rw [eps,eps,pow_succ,div_div]
    linarith only [he,ha,hs',norm_sub_norm_le (G.meanCube (k+1) f) (G.meanCube (k+1) F)]
  obtain ⟨W,hW,hD,hB,J,hJ,hI,hp⟩ := h G hs F hF h₁
  refine ⟨W,hW,hD,hB,J,hJ,hI,?_⟩
  have hd' := (Model.pairing_stable hf hb F J hJ).trans (hd.trans (min_le_right _ _))
  have hs' : eps (l+1) = eps l/2 := by rw [eps,eps,pow_succ,div_div]
  linarith only [hp,hd',hs',norm_sub_norm_le (G.pairing F J) (G.pairing f J)]

/-- Use the same scale for every exponent up to k, including exponent zero. -/
private theorem profile_scale (c k q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ n : ℕ, 2 ≤ n ∧ eps n ≤ δ^q ∧
        (∀ j : ℕ, j ≤ k → c*(n+1)^j ≤ ⌊(C:ℝ) * Real.logb 2 (2/δ)^j⌋₊) ∧
        (δ/2)^C ≤ eps (c*(n+1)+1) := by
  let a := c*(q+1)+1
  let C := c*(12*(q+1))^k + 12*a
  have hC : 12*a ≤ C := Nat.le_add_left _ _
  refine ⟨C,by unfold a at hC; omega,?_⟩
  intro δ hδ hu
  obtain ⟨ht,m,hm,hle,hd,hs⟩ := Control.Period.choose_scale hδ hu
  refine ⟨m*q,hm.trans (Nat.le_mul_of_pos_right _ hq),?_,?_,?_⟩
  · rw [eps_pow]
    exact pow_le_pow_left₀ (eps_pos m).le (hd.trans (div_le_self hδ.le (by norm_num))) _
  · intro j hj
    have hn : ((m*q+1:ℕ):ℝ) ≤ (12*((q:ℝ)+1)) * Real.logb 2 (2/δ) := by
      push_cast
      nlinarith only [ht,hle,mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) q)]
    have hu' : c * (12*(q+1))^j ≤ C :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hj)).trans
        (Nat.le_add_right _ _)
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn j)
      (Nat.cast_nonneg c)).trans
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu') (pow_nonneg (zero_le_one.trans ht) _)
  · have hcost : c*(m*q+1)+1 ≤ m*a := by
      unfold a
      nlinarith only [hm,Nat.mul_le_mul_left c hm]
    refine (pow_le_pow_of_le_one (by positivity : 0 ≤ δ/2) (by linarith) hC).trans ?_
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) hs a).trans ?_
    rw [show (1:ℝ)/2^m = eps m from rfl,← eps_pow]
    exact eps_le hcost

theorem haar_measurable_exact (k : ℕ) (h : HaarBoundExact k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : G.Space → ℂ,
      AEStronglyMeasurable f G.haar → (∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) →
      δ^(2^(k+1):ℕ) ≤ ‖G.meanCube (k+1) f‖ →
      G.CaptureExact f (fun i => ⌊(C:ℝ) * Real.logb 2 (2/δ)^(k-i)⌋₊)
        ⌊(C:ℝ) * Real.logb 2 (2/δ)^(k-1)⌋₊ ((δ/2)^C) := by
  obtain ⟨c,_,H⟩ := h
  obtain ⟨C,hC,hscale⟩ := profile_scale c k (2^(k+1)) (Nat.one_le_pow _ _ (by decide))
  refine ⟨C,hC,?_⟩
  intro d G hs δ hδ hu f hf hb he
  obtain ⟨n,hn,hp,hD,hb'⟩ := hscale δ hδ hu
  obtain ⟨W,hW,hProfile,hCost,A,hA,hi,hpair⟩ :=
    approximate_exact (H (n := n+1) (by omega)) hs hf hb (hp.trans he)
  exact ⟨W,hW,fun i hi => (hProfile i hi).trans (hD _ (Nat.sub_le _ _)),
    hCost.mono (hD _ (Nat.sub_le _ _)),A,hA,hi,hb'.trans hpair⟩


theorem Model.CaptureExact.intrinsic_profile (h : G.CaptureExact f D B η) (hη : 0 ≤ η)
    (hf : AEStronglyMeasurable f G.haar) (hb : ∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) :
    ∃ (K : Subgroup G.Point) (_ : K.Normal) (W : Submodule ℚ (VecQ d)),
      G.ideal W ∧ IsClosed (K : Set G.Point) ∧ IsConnected (K : Set G.Point) ∧
      CompactSpace (K ⧸ G.lattice.comap K.subtype) ∧
      DiscreteTopology (quotientLattice G K) ∧ CompactSpace ((G.Point ⧸ K) ⧸ quotientLattice G K) ∧
      Continuous (quotientProj G K) ∧ Function.Surjective (quotientProj G K) ∧
      (∀ x, G.ofVec x ∈ K ↔ G.log x ∈ realSpace W) ∧
      (∃ E : (G.Point ⧸ K) ≃ₜ (Vec d ⧸ realSpace W),
        ∀ x, E (QuotientGroup.mk (G.ofVec x)) = Submodule.Quotient.mk (G.log x)) ∧
      G.Profile W D ∧ G.JointCost W B ∧ finrank ℝ (Vec d ⧸ realSpace W) ≤ D 1 ∧ G.Factor W ∧
      η^2 ≤ ∫ x, ‖G.haar[f | quotientSigma G K] x‖^2 ∂G.haar := by
  obtain ⟨W,hW,hD,hB,A,hu,hi,hp⟩ := h
  obtain ⟨e,J,_,_,π,hπ,hker,Y,hY⟩ := G.factor_readout W hW A hi
  have hk (x) : G.ofVec x ∈ π.kernel ↔ G.log x ∈ realSpace W := (π.mem_kernel x).trans (hker x)
  have hy (y) : ‖Y y‖ ≤ 1 := by
    obtain ⟨x,rfl⟩ := hπ.onto_induced y
    rw [hY]
    exact hu x
  rw [← show Y ∘ hπ.induced = A from funext hY] at hp
  have hq := quotientProj_quotient G π.kernel
  exact ⟨π.kernel, π.groupMap.normal_ker, W, hW, π.kernel_closed hπ.cont,
    π.connected_kernel hπ.cont, π.kernel_cocompact hπ.cont, π.projected_discrete hπ.cont,
    quotient_compact G π.kernel, hq.continuous, hq.surjective, hk, quotient_chart G π.kernel hk,
    hD, hB, (realSpace_codim W).le.trans hD.total, G.factor W hW,
    (pow_le_pow_left₀ hη hp 2).trans (hπ.pairing_sq_le_mass hf hb Y hy)⟩

theorem haar_projection_exact (k : ℕ) (h : HaarBoundExact k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ f : G.Space → ℂ,
      AEStronglyMeasurable f G.haar → (∀ᵐ x ∂G.haar, ‖f x‖ ≤ 1) →
      δ^(2^(k+1):ℕ) ≤ ‖G.meanCube (k+1) f‖ →
      ∃ (K : Subgroup G.Point) (_ : K.Normal) (W : Submodule ℚ (VecQ d)),
        G.ideal W ∧ IsClosed (K : Set G.Point) ∧ IsConnected (K : Set G.Point) ∧
        CompactSpace (K ⧸ G.lattice.comap K.subtype) ∧
        DiscreteTopology (quotientLattice G K) ∧ CompactSpace ((G.Point ⧸ K) ⧸ quotientLattice G K) ∧
        Continuous (quotientProj G K) ∧ Function.Surjective (quotientProj G K) ∧
        (∀ x, G.ofVec x ∈ K ↔ G.log x ∈ realSpace W) ∧
        (∃ E : (G.Point ⧸ K) ≃ₜ (Vec d ⧸ realSpace W),
          ∀ x, E (QuotientGroup.mk (G.ofVec x)) = Submodule.Quotient.mk (G.log x)) ∧
        G.Profile W (fun i => ⌊(C:ℝ) * Real.logb 2 (2/δ)^(k-i)⌋₊) ∧
        G.JointCost W ⌊(C:ℝ) * Real.logb 2 (2/δ)^(k-1)⌋₊ ∧
        (finrank ℝ (Vec d ⧸ realSpace W) : ℝ) ≤ C * Real.logb 2 (2/δ)^(k-1) ∧
        G.Factor W ∧ (δ/2)^C ≤ ∫ x, ‖G.haar[f | quotientSigma G K] x‖^2 ∂G.haar := by
  obtain ⟨c,hc,H⟩ := haar_measurable_exact k h
  refine ⟨c*2,by omega,?_⟩
  intro d G hs δ hδ hu f hf hb he
  obtain ⟨K,hK,W,hW,hcl,hcn,hcc,hdis,hco,hc',ho,hkw,hE,hD,hB,hd,hF,hp⟩ :=
    (H G hs δ hδ hu f hf hb he).intrinsic_profile (by positivity) hf hb
  have hl : 0 ≤ Real.logb 2 (2/δ) := zero_le_one.trans (Control.Period.choose_scale hδ hu).1
  have hle (j : ℕ) : (c:ℝ)*Real.logb 2 (2/δ)^j ≤ ((c*2:ℕ):ℝ)*Real.logb 2 (2/δ)^j :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (pow_nonneg hl _)
  have hdim : (finrank ℝ (Vec d ⧸ realSpace W) : ℝ) ≤
      ((c*2:ℕ):ℝ) * Real.logb 2 (2/δ)^(k-1) := by
    refine (Nat.cast_le.mpr hd).trans ?_
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hl _))).trans (hle _)
  rw [← pow_mul] at hp
  exact ⟨K,hK,W,hW,hcl,hcn,hcc,hdis,hco,hc',ho,hkw,hE,
    fun i hi => (hD i hi).trans (Nat.floor_mono (hle _)),
    hB.mono (Nat.floor_mono (hle _)),hdim,hF,hp⟩

#print axioms haar_measurable_exact
#print axioms Model.CaptureExact.intrinsic_profile
#print axioms haar_projection_exact
end Cyclic.Orders.Nil
end
