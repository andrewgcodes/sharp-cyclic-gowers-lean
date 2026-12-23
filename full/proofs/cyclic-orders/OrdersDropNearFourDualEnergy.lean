import OrdersDropNearFourDualCover

noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Dual
open Finset MeasureTheory Module UnitAddTorus Denom.Scalar
open Sharp (Torus haar Z)
open Filter
open scoped Classical BigOperators RealInnerProductSpace Topology ComplexConjugate
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} {R r δ : ℝ}

local instance hHaar (d : ℕ) : Measure.IsAddHaarMeasure (haar d) :=
  Measure.pi.isAddHaarMeasure _

variable (A : Chart E d R) (X : E →ₗ[ℝ] ℝ)

def energy (r : ℝ) := ∫ t, ‖tent A X r t‖^2 ∂haar d

variable [FiniteDimensional ℝ E]

lemma energy_pos (hr : 0 < r) (hs : r ≤ R/4) : 0 < energy A X r := by
  have hc := (continuous_tent A X hs).norm.pow 2
  apply integral_pos_of_integrable_nonneg_nonzero (x:=A.q 0) hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun _ => sq_nonneg _)
  change ‖tent A X r (A.q 0)‖^2 ≠ 0
  rw [norm_at A X _ (by rw [norm_zero]; linarith [A.pos]),norm_zero,sub_zero,max_eq_left hr.le]
  exact pow_ne_zero _ hr.ne'

lemma energy_le (e : OrthonormalBasis (Fin d) ℝ E) (hr : 0 < r) (hs : 2*r ≤ R/4) :
    energy A X (2*r) ≤ (16 * Fintype.card (Labels d):ℝ) * energy A X r := by
  obtain ⟨w,hw⟩ := cover e hr
  let f := fun t => ‖tent A X r t‖^2
  let g := fun (i : Labels d) t => f (t + A.q (-w i))
  have hi (i) : Integrable (g i) (haar d) :=
    (((continuous_tent A X (by linarith : r ≤ R/4)).norm.pow 2).comp
      (continuous_id.add continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hu (t) : ‖tent A X (2*r) t‖^2 ≤ 16 * (∑ i, g i t) := by
    by_cases h : tent A X (2*r) t = 0
    · rw [h,norm_zero,zero_pow (by decide)]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
    obtain ⟨z,rfl,hz⟩ := active A X h
    obtain ⟨i,hz'⟩ := hw z hz.le
    have hb : r/2 ≤ ‖tent A X r (A.q z + A.q (-w i))‖ := by
      rw [←map_add,←sub_eq_add_neg,norm_at A X _ (hz'.trans (by linarith))]
      exact le_max_of_le_left (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (single_le_sum (s:=univ) (f:=fun i => g i (A.q z)) (fun _ _ => sq_nonneg _) (mem_univ i))
      (by norm_num : (0:ℝ) ≤ 16))
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le A X (by positivity)
      (show 2*r ≤ R/2 by linarith) (A.q z)) 2).trans ?_
    change (2*r)^2 ≤ 16*‖tent A X r (A.q z + A.q (-w i))‖^2
    linarith only [pow_le_pow_left₀ (half_pos hr).le hb 2]
  apply le_trans (integral_mono (((continuous_tent A X hs).norm.pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((integrable_finsetSum _ (fun i _ => hi i)).const_mul 16) hu)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  have he (i) : (∫ t, g i t ∂haar d) = energy A X r := integral_add_right_eq_self f _
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  exact le_rfl

def gap (R : ℝ) (d : ℕ) := R/8/(steps d:ℝ)

lemma gap_pos (hR : 0 < R) (d : ℕ) : 0 < gap R d := by
  unfold gap steps
  positivity

lemma select (e : OrthonormalBasis (Fin d) ℝ E) :
    ∃ r, 0 < r ∧ r + gap R d ≤ R/4 ∧
      energy A X (r+gap R d) ≤ 2 * energy A X r := by
  let a := R/8
  let s := gap R d
  let u := fun k : ℕ => a + (k:ℝ)*s
  have ha : 0 < a := by unfold a; linarith [A.pos]
  have hs : 0 < s := gap_pos A.pos d
  have hlast : u (steps d) = 2*a := by
    have h : 0 < (steps d:ℝ) := by unfold steps; positivity
    change a + (steps d:ℝ)*(a/(steps d:ℝ)) = 2*a
    field_simp
    ring
  have hu (i j : ℕ) (h : i ≤ j) : u i ≤ u j :=
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hs.le) _
  have hi : 2*a ≤ R/4 := by unfold a; linarith
  by_contra! h
  have lo (k : ℕ) (hk : k ≤ steps d) : (2:ℝ)^k * energy A X a ≤ energy A X (u k) := by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      have he : u (k+1) = u k + s := by simp [u,add_mul,add_assoc]
      have hh : u k + s ≤ R/4 := by rw [←he]; exact (hu _ _ hk).trans (hlast.le.trans hi)
      rw [pow_succ',mul_assoc,he]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans
        (h (u k) (by unfold u; positivity) hh).le
  have hp := lo _ le_rfl
  rw [hlast] at hp
  have hc : (16 * Fintype.card (Labels d):ℝ) < 2^steps d := by exact_mod_cast label_count d
  exact (not_lt_of_ge (hp.trans (energy_le A X e ha hi)))
    (mul_lt_mul_of_pos_right hc (energy_pos A X ha (by linarith)))

end Cyclic.Orders.NearFour.Metric.Dual
end
