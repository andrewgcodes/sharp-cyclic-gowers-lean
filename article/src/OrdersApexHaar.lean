import OrdersApexRates
import OrdersLayersDefs

/-! The same dyadic parameter gives the sharp layer profile and
the joint tensor budget, even for layers whose exponent is zero. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module
set_option autoImplicit false
variable {k : ℕ}

theorem HaarBoundExact.exact_haar (h : HaarBoundExact k) : Goal.ExactHaar k := by
  obtain ⟨a,ha,H⟩ := h
  refine ⟨a,ha,?_⟩
  intro n hn d G hs F hf he
  exact (H hn G hs F hf he).capture

private lemma smaller_power {x y a C : ℝ} {r e : ℕ} (ha : 0 ≤ a)
    (hc : a ≤ C) (hx : 0 ≤ x) (hy : 0 < y) (he : r ≤ e)
    (h : a*x^e ≤ C*y^e) : a*x^r ≤ C*y^r := by
  rcases le_total x y with hxy | hyx
  · exact mul_le_mul hc (pow_le_pow_left₀ hx hxy _) (pow_nonneg hx _) (ha.trans hc)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc] at h
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyx m) (by positivity : 0 ≤ a*x^r)).trans h)
    (pow_pos hy _)

theorem HaarBoundExact.profile (h : HaarBoundExact k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ F : G.Readout, (∀ x, ‖F x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      δ^(2^(k+1):ℕ) ≤ ‖G.meanCube (k+1) F‖ →
      ∃ W : Submodule ℚ (VecQ d), G.ideal W ∧
        (∀ i, 1 ≤ i → (finrank ℚ ((G.layerQ i).map W.mkQ) : ℝ) ≤
          C * Real.logb 2 (2/δ)^(k-i)) ∧
        (∃ b : ℕ, G.JointCost W b ∧ (b : ℝ) ≤ C * Real.logb 2 (2/δ)^(k-1)) ∧
        ∃ A : G.Readout, (∀ x, ‖A x‖ ≤ 1) ∧ G.invariantBy W A ∧
          (δ/2)^C ≤ ‖G.pairing F A‖ := by
  obtain ⟨a,ha,H⟩ := h
  obtain ⟨b,hb,sc⟩ := scale_cube_exact a (2^(k+1)) (k-1) ha (Nat.succ_le_of_lt (by positivity))
  refine ⟨a+b,by omega,?_⟩
  intro d G hs F hf δ hδ hu he
  obtain ⟨n,hn,hc,hd,hp⟩ := sc δ hδ hu
  obtain ⟨W,hw,hr,hcost,A,hA,hi,hpair⟩ := H hn G hs F hf (hc.trans he)
  have hl : 0 < Real.logb 2 (2/δ) :=
    lt_of_lt_of_le zero_lt_one (Control.Period.choose_scale hδ hu).1
  have hdim := hd.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left b a))
    (pow_nonneg hl.le _))
  refine ⟨W,hw,?_,⟨_,hcost,hdim⟩,A,hA,hi,?_⟩
  · intro i h1
    refine (Nat.cast_le.mpr (hr i h1)).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow] at hdim ⊢
    exact smaller_power (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_add_right _ _))
      (Nat.cast_nonneg _) hl (by omega) hdim
  exact (pow_le_pow_of_le_one (by positivity : 0 ≤ δ/2) (by linarith)
    (Nat.le_add_left b a)).trans (hp.trans hpair)

#print axioms HaarBoundExact.exact_haar
#print axioms HaarBoundExact.profile
end Cyclic.Orders.Nil
end
