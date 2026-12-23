import OrdersDropNearFourDualMotion

/-! On each finite frequency set, take the translation step small enough
that every relevant real phase can be read without wrapping. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Dual
open Finset MeasureTheory Module UnitAddTorus Denom.Scalar
open Sharp (Torus haar Z)
open Filter
open scoped Classical BigOperators RealInnerProductSpace Topology ComplexConjugate
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} {R r δ : ℝ}
variable [FiniteDimensional ℝ E]
variable (A : Chart E d R) (X : E →ₗ[ℝ] ℝ)

def weight (r : ℝ) (m : Sharp.Z d) := ‖mFourierCoeff (tent A X r) m‖^2
def defect (z : E) (m : Sharp.Z d) := A.mode m z - X z

omit [FiniteDimensional ℝ E] in
lemma small_step (z : E) (S : Finset (Sharp.Z d)) :
    ∃ s : ℝ, 0 < s ∧ s ≤ R/4 ∧ ∀ m ∈ S, |defect A X (s • z) m| < 1/2 := by
  let b := ∑ m ∈ S, |defect A X z m|
  have hb : 0 ≤ b := sum_nonneg fun _ _ => abs_nonneg _
  let s := min (R/4) (1/(4*(b+1)))
  have hs : 0 < s := lt_min (by linarith [A.pos]) (by positivity)
  refine ⟨s,hs,min_le_left _ _,fun m hm => ?_⟩
  have hm' : |defect A X z m| ≤ b := single_le_sum (f:=fun m => |defect A X z m|) (fun _ _ => abs_nonneg _) hm
  have ht : s * (4*(b+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he : defect A X (s • z) m = s * defect A X z m := by
    simp [defect,mul_sub]
  rw [he,abs_mul,abs_of_pos hs]
  linarith only [ht,hs,mul_le_mul_of_nonneg_left hm' hs.le]

lemma one (hs : r+δ ≤ R/4) (hd : 0 < δ)
    (he : energy A X (r+δ) ≤ 2*energy A X r)
    (z : E) (hz : ‖z‖ = 1) (S : Finset (Sharp.Z d)) :
    (∑ m ∈ S, δ^2 * (defect A X z m)^2 * weight A X r m) ≤ 4 * energy A X r := by
  obtain ⟨s,hp,hs',hm⟩ := small_step A X z S
  let h := s • z
  have hh : ‖h‖ = s := by rw [show h = _ from rfl,norm_smul,hz,mul_one,
    Real.norm_eq_abs,abs_of_pos hp]
  have hr : r ≤ R/4 := by linarith
  have hb := Sharp.torus_bessel ((continuous_motion A X hr h).memLp_of_hasCompactSupport
    (.of_compactSpace _)) S
  have hu := (mul_le_mul_of_nonneg_left hb (sq_nonneg δ)).trans
    (motion_energy A X hs hd he (hh.le.trans hs'))
  rw [hh] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  refine le_trans ?_ (hu.trans_eq (by ring))
  rw [Sharp.mass,mul_sum,mul_sum]
  apply sum_le_sum
  intro m hmem
  have hg := phase_dist (x:=A.mode m h) (y:=X h) (hm m hmem)
  have hd' : A.mode m h - X h = s * defect A X z m := by
    simp only [defect,h,map_smul,smul_eq_mul,mul_sub]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [hd',sq_abs,mul_pow] at h₁
  rw [coeff_motion A X hr,norm_mul,mul_pow]
  change s^2*(δ^2* (defect A X z m)^2 * weight A X r m) ≤
    δ^2 * (‖phase (A.mode m h) - phase (X h)‖^2 * weight A X r m)
  have hw : 0 ≤ weight A X r m := sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg δ) hw)]

lemma heavy (hr : 0 < r) (hs : r ≤ R/4) :
    ∃ S : Finset (Sharp.Z d), energy A X r < 2 * ∑ m ∈ S, weight A X r m := by
  have h := Sharp.torus_parseval ((continuous_tent A X hs).memLp_of_hasCompactSupport
    (.of_compactSpace _))
  have hp := energy_pos A X hr hs
  obtain ⟨S,hS⟩ := (h.eventually (lt_mem_nhds
    (show energy A X r/2 < energy A X r by linarith))).exists
  change energy A X r / 2 < ∑ m ∈ S, weight A X r m at hS
  exact ⟨S,by linarith⟩

lemma choose_mode (e : OrthonormalBasis (Fin d) ℝ E) :
    ∃ m, ∀ i, |defect A X (e i) m| ≤ 4*(d+1:ℝ)/gap R d := by
  obtain ⟨r,hr,hs,he⟩ := select A X e
  have hd := gap_pos A.pos d
  have hu := one A X hs hd he
  have hr' : r ≤ R/4 := by linarith
  obtain ⟨S,hS⟩ := heavy A X hr hr'
  let Y := energy A X r
  let cost := fun m => ∑ i, (gap R d)^2 * (defect A X (e i) m)^2
  have htot : (∑ m ∈ S, cost m * weight A X r m) ≤ d*(4*Y) := by
    simp only [cost,sum_mul]
    rw [sum_comm]
    exact (sum_le_sum (fun i _ => hu (e i) (e.norm_eq_one i) S)).trans_eq
      (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
  have hsel : ∃ m ∈ S, cost m ≤ 8*((d:ℝ)+1) := by
    by_contra! bad
    have hlo : 8*((d:ℝ)+1) * (∑ m ∈ S, weight A X r m) ≤ d*(4*Y) := by
      rw [mul_sum]
      exact (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (bad i hi).le
        (show 0 ≤ weight A X r i from sq_nonneg _))).trans htot
    have hy : 0 < Y := energy_pos A X hr hr'
    have hm := mul_lt_mul_of_pos_left hS (show 0 < 4*((d:ℝ)+1) by positivity)
    change 4*((d:ℝ)+1)*Y < _ at hm
    linarith only [hm,hlo,hy]
  obtain ⟨m,_,hm⟩ := hsel
  refine ⟨m,fun i => ?_⟩
  rw [le_div_iff₀ hd]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,sq_abs,mul_comm]
  have hi : (gap R d)^2 * (defect A X (e i) m)^2 ≤ cost m :=
    single_le_sum (f:=fun i => (gap R d)^2 * (defect A X (e i) m)^2)
      (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)
  exact (hi.trans hm).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) d])

end Cyclic.Orders.NearFour.Metric.Dual
end
