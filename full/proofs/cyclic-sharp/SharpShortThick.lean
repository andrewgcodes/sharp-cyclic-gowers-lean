import SharpShortThickEnergy

/-! The noncompact support theorem with an explicit constant-factor
loss on the logarithmic scale. The directions can be chosen after the
frequency set, so extra frequencies may be imposed freely. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset UnitAddTorus
open scoped Classical
set_option autoImplicit false

lemma budget (C n : ℕ) (hn : 2 ≤ n) :
    eps ((C+2)*n) * (2:ℝ)^n + eps ((C+2)*n) ≤ eps (C*n) := by
  have hn' : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) (by omega)
  have he : eps ((C+2)*n) * ((2:ℝ)^n * 2^n) = eps (C*n) := by
    rw [eps,eps,add_mul,two_mul,pow_add,pow_add]
    field_simp
  rw [← he]
  have hh : (2:ℝ)^n + 1 ≤ 2^n * 2^n := by nlinarith
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hh (eps_positive ((C+2)*n)).le

theorem thick : Statement := by
  obtain ⟨C,hC,H⟩ := joint_rank
  refine ⟨C+2,by omega,?_⟩
  intro d m n M D hn hD hl hs hw hc
  let S := hl.toFinset
  have h : Supported D S := fun x hx => hl.mem_toFinset.mpr ⟨x,hx,rfl⟩
  obtain ⟨W,hr,hm⟩ := H hn hD h hs hw hc
  refine ⟨W.image (fst d m),(projected_rank W).trans
    (hr.trans (Nat.mul_le_mul_right n (Nat.le_add_right _ _))),?_⟩
  intro s ι hi hk
  let ρ := eps ((C+2)*n)
  refine ⟨heavy D ι ρ,heavy_sub _ _ _,heavy_measurable hD hi ρ,?_,fun x hx =>
    heavy_weight hD hi x hx⟩
  exact le_of_add_le_add_left ((budget C n hn).trans
    (hm.trans (mass_heavy_le hD hi h hs W hk (eps_positive _).le)))

theorem active : ActiveStatement := by
  obtain ⟨C,hC,H⟩ := thick
  refine ⟨C,hC,?_⟩
  intro d m n r M D hn hD hl hs hM hnarrow hc
  obtain ⟨W,hr,hw⟩ := H M D hn hD hl hs (nowrap_active hM hnarrow) hc
  refine ⟨W,hr,?_⟩
  intro s ι hi ht hk
  obtain ⟨B,hBD,hB,hb,hth⟩ := hw ι hi hk
  refine ⟨B,hBD,hB,hb,?_⟩
  intro x hx
  have he (t : Torus s) := inactive_shift hM x (ι t) (ht t)
  simp_rw [he]
  exact hth x hx

#print axioms thick
#print axioms active
end Cyclic.Sharp.Thick
end
