import OrdersCoordNearFourMetric

/-! Simultaneous matching at dyadic scale. A common radius covers
every retained point. The cost depends only on that radius, not the
number of clock evaluations or the size of any readout coefficient. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
set_option autoImplicit false

theorem matching : MatchingTheorem := by
  obtain ⟨C,_,h⟩ := metric_transport
  refine ⟨2*(C+26),by omega,?_⟩
  intro r s m G N hN hsize hm
  let R := (2:ℝ)^(2*N)
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have h4 : (4:ℝ) ≤ 2^N := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_right₀ h2 hN
  have hsq : R = ((2:ℝ)^N)^2 := by rw [← pow_mul,Nat.mul_comm]
  have hR : 16 ≤ R := by rw [hsq]; nlinarith
  have hR' : 1 ≤ R := by linarith
  have hbox : 2*(2:ℝ)^N + 1 ≤ R := by rw [hsq]; nlinarith
  have hi : (r:ℝ)+s+2 ≤ R := by
    have hu : (r:ℝ)+s+2 ≤ 2^N := by exact_mod_cast hsize
    linarith
  have hlarge : (2:ℝ)^(2*(C+26)*N) = R^(C+26) := by
    unfold R
    rw [← pow_mul]
    congr 1
    ring
  rw [hlarge]
  have hbound : r+s+2 ≤ 2^(2*N) :=
    hsize.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : cost r s R ≤ R^24 := by
    have ht := cost_le (r := r) (s := s) (n := 2*N)
      (by omega) (by omega) (by omega) hR' (le_refl R)
    rw [Nat.mul_comm 24,pow_mul] at ht
    exact ht
  intro p inst S v v' t t' z z' δ hδ hd hout hs
  have htr := h (p := p) (N := N) G hR hi hbox hδ hd
  have hmout := htr _ _ _ _ hout
  have hmin := htr v' v t' t (by rw [gap_symm]; exact hout)
  have hd' := (small_radius hR (by positivity) (radius_cost C hR hd)).2
  refine align hm z z' hmout hmin (fun i => htr _ _ _ _ (hs i)) hd' hR' hbox ?_ ?_
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR' (by omega)) hδ
  have h50 : 50*cost r s R ≤ R^26 := by
    exact (mul_le_mul (by nlinarith : (50:ℝ) ≤ R^2) hc
      (zero_le_one.trans (one_le_cost r s hR')) (sq_nonneg R)).trans_eq
        (by rw [← pow_add])
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hδ
  rw [add_comm C,pow_add]
  exact mul_le_mul_of_nonneg_right h50 (by positivity)

#print axioms matching
end Cyclic.Orders.NearFour.Gate
