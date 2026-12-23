import SharpPartnersPhase
import SharpCoordTime

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Sparse Filter Topology
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {r p : ℕ}

namespace Clock

open Metric Finset
variable {δ : ℝ}

def gap (x : ℝ) : ℝ := infDist (x+1/2) (Set.range (fun n : ℤ => (n:ℝ)))

lemma gap_nonneg (x : ℝ) : 0 ≤ gap x := infDist_nonneg

lemma gap_lt {x δ : ℝ} : gap x < δ ↔ ∃ n : ℤ, |x+1/2-n| < δ := by
  rw [gap,infDist_lt_iff (Set.range_nonempty _)]
  simp only [Set.mem_range,exists_exists_eq_and,Real.dist_eq]

lemma gap_zero {x : ℝ} (n : ℤ) (hx : x+1/2 = (n:ℝ)) : gap x = 0 :=
  infDist_zero_of_mem ⟨n,hx.symm⟩

lemma gap_add (x : ℝ) (k : ℤ) : gap (x+k) = gap x := by
  apply le_antisymm
  · apply (le_infDist (Set.range_nonempty _)).mpr
    rintro _ ⟨n,rfl⟩
    apply (infDist_le_dist_of_mem (Set.mem_range_self (f := fun i : ℤ => (i:ℝ)) (k+n))).trans_eq
    rw [Real.dist_eq,Real.dist_eq,Int.cast_add]
    congr 1
    ring
  · apply (le_infDist (Set.range_nonempty _)).mpr
    rintro _ ⟨n,rfl⟩
    apply (infDist_le_dist_of_mem (Set.mem_range_self (f := fun i : ℤ => (i:ℝ)) (n-k))).trans_eq
    rw [Real.dist_eq,Real.dist_eq,Int.cast_sub]
    congr 1
    ring

lemma gap_continuous : Continuous gap :=
  (continuous_infDist_pt _).comp (continuous_id.add continuous_const)

/-- The amplitude vanishes at a tie, and is one outside the chosen strip. -/
def window (δ x : ℝ) : ℝ := min 1 (gap x / δ)
def mask (δ : ℝ) (a : Vec r) := ∏ i, window δ (a i)

lemma mask_nonneg (hd : 0 < δ) (a : Vec r) : 0 ≤ mask δ a :=
  prod_nonneg fun _ _ => le_min zero_le_one (div_nonneg (gap_nonneg _) hd.le)

lemma mask_le (hd : 0 < δ) (a : Vec r) : mask δ a ≤ 1 :=
  prod_le_one (fun _ _ => le_min zero_le_one (div_nonneg (gap_nonneg _) hd.le))
    (fun _ _ => min_le_left _ _)

lemma mask_add (δ : ℝ) (a : Vec r) (k : Z r) :
    mask δ (a + Vertical.realZ k) = mask δ a := by
  simp only [mask,window,Pi.add_apply,Vertical.realZ,gap_add]

lemma mask_zero (δ : ℝ) (a : Vec r) {i : Fin r} (hi : gap (a i) = 0) : mask δ a = 0 := by
  apply prod_eq_zero (mem_univ i)
  simp [window,hi]

lemma mask_one (hd : 0 < δ) {a : Vec r} (ha : ∀ i, δ ≤ gap (a i)) : mask δ a = 1 :=
  prod_eq_one fun i _ => min_eq_left ((le_div_iff₀ hd).mpr (by simpa using ha i))

lemma mask_continuous (δ : ℝ) : Continuous (mask (r := r) δ) :=
  continuous_finsetProd _ fun i _ =>
    continuous_const.min ((gap_continuous.comp (continuous_apply i)).div_const _)

lemma time_continuous (r : ℕ) : Continuous (time r) :=
  continuous_pi fun i => continuous_apply (timeIndex i)

lemma stable_round {x : ℝ} (hx : gap x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ⌊y+1/2⌋ = ⌊x+1/2⌋ := by
  have hl : (⌊x+1/2⌋:ℝ) < x+1/2 := (Int.floor_le _).lt_of_ne fun h =>
    hx (gap_zero _ h.symm)
  have hm := Ioo_mem_nhds hl (Int.lt_floor_add_one _)
  have ht : Tendsto (fun y : ℝ => y + 1/2) (𝓝 x) (𝓝 (x+1/2)) :=
    (continuous_id.add continuous_const).tendsto x
  filter_upwards [ht hm] with y hy
  exact Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩

lemma stable {x : Vec (dim r)} (h : ∀ i, gap (time r x i) ≠ 0) :
    ∀ᶠ y in 𝓝 x, rounded (time r y) = rounded (time r x) := by
  have ht (i) : ∀ᶠ y in 𝓝 x, ⌊time r y i + 1/2⌋ = ⌊time r x i + 1/2⌋ :=
    ((continuous_apply i).comp (time_continuous r)).continuousAt.eventually (stable_round (h i))
  exact (eventually_all.mpr ht).mono fun _ hy => funext hy

#print axioms stable
end Clock

end Cyclic.Sharp.Obstruction
end
