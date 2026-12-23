import SharpDescentSignal

/-! Translating in one vertical circle kills all Fourier coefficients
off the prescribed tensor. Bessel therefore bounds the full mass of any
finite collection by the measure of the cylinders whose tensors occur. -/
noncomputable section
namespace Cyclic.Sharp.Lower
open Counting MeasureTheory UnitAddTorus Finset
open scoped Classical
open Cyclic.DescentSharp (Index limit)
set_option autoImplicit false

variable {r b M : ℕ}

lemma flip {d : ℕ} (k : Z d) {i : Fin d} (hi : k i ≠ 0) (x : Torus d) :
    mFourier k (x + Pi.single i (↑((1:ℝ)/2/(k i:ℝ)) : UnitAddCircle)) = -mFourier k x := by
  let y : Torus d := Pi.single i (↑((1:ℝ)/2/(k i:ℝ)) : UnitAddCircle)
  change (∏ j, (fourier (k j) ((x+y) j):ℂ)) = -(∏ j, (fourier (k j) (x j):ℂ))
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ
    (fun j => (fourier (k j) (x j):ℂ)) (mem_univ i)]
  have he : (x+y) i = x i + ↑((1:ℝ)/2/(k i:ℝ)) := by simp [y]
  rw [he,fourier_add_half_inv_index hi zero_lt_one,neg_mul]
  congr 2
  apply prod_congr rfl
  intro j hj
  simp [y,(mem_erase.mp hj).1]

lemma coeff_zero (t : Pair r b) (k : Z (dim r)) {a : Index r}
    (ha : k (vert a) ≠ tensor t a) : mFourierCoeff (wave t) k = 0 := by
  let l := -k + freq t
  let i := vert a
  have hi : l i ≠ 0 := by simp [l,i,neg_add_eq_zero,ha]
  let y : Torus (dim r) := Pi.single i (↑((1:ℝ)/2/(l i:ℝ)) : UnitAddCircle)
  have hy : y 0 = 0 := Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm _
  rw [coeff_integral]
  apply integral_eq_zero_of_add_right_eq_neg (g := y)
  intro x
  have h : x+y ∈ tile t ↔ x ∈ tile t := by simp [tile,arc,cell,hy]
  by_cases hx : x ∈ tile t
  · rw [wave,Set.indicator_of_mem (h.mpr hx),Set.indicator_of_mem hx,
      ← mFourier_add,← mFourier_add]
    exact flip l hi x
  · rw [wave,Set.indicator_of_notMem (mt h.mp hx),Set.indicator_of_notMem hx,
      mul_zero,mul_zero,neg_zero]

lemma coeff_signal (A : Finset (Pair r b)) (k : Z (dim r)) :
    mFourierCoeff (signal A) k = ∑ t ∈ A, mFourierCoeff (wave t) k := by
  simp only [coeff_integral,signal,mul_sum]
  exact integral_finsetSum A (fun t _ => coeff_integrable (wave_L2 t) (-k))

theorem project_mass (S : Finset (Z (dim r))) :
    mass (mFourierCoeff (exampleFn r b)) S =
      mass (mFourierCoeff (signal (hit b S))) S := by
  unfold mass
  apply sum_congr rfl
  intro k hk
  rw [exampleFn,coeff_signal,coeff_signal]
  have hh : (∑ t ∈ hit b S, mFourierCoeff (wave t) k) =
      ∑ t : Pair r b, mFourierCoeff (wave t) k := by
    apply sum_subset (subset_univ _)
    intro t _ ht
    have hne : ∃ a, k (vert a) ≠ tensor t a := by
      by_contra! h
      exact ht (mem_filter.mpr ⟨mem_univ _,k,hk,h⟩)
    obtain ⟨a,ha⟩ := hne
    exact coeff_zero t k ha
  rw [hh]

lemma volume_scale (r b : ℕ) : size (Pair r b) ≤ (limit r b:ℝ) := by
  have he : Fintype.card (Pair r b) = b^(r+r) := by
    simp [Pair,DescentSharp.Grid,DescentSharp.Word,pow_add]
  rw [size,he,limit]
  exact Nat.cast_le.mpr (Nat.pow_le_pow_left (by omega) _)

theorem small_mass (hM : 1 ≤ M) (S : Finset (Z (dim r))) (h : rank (diff S) < r^2) :
    mass (mFourierCoeff (exampleFn r (8*M))) S ≤ 2/(M:ℝ) := by
  let b := 8*M
  have hb : 0 < b := by unfold b; omega
  have hn : 0 < (limit r b:ℝ) := by unfold limit; positivity
  have hm : 0 < (M:ℝ) := by positivity
  rw [project_mass]
  apply (torus_bessel (signal_L2 hb _) S).trans
  apply (signal_energy hb _).trans
  have hh := (hit_small (b := b) h).trans
    (mul_le_mul_of_nonneg_left (volume_scale r b) (by norm_num : (0:ℝ) ≤ 2))
  have he : (b:ℝ) = 8*M := by simp [b]
  rw [he] at hh
  rw [← mul_div_assoc,div_le_div_iff₀ hn hm]
  linarith only [hh,hn]

#print axioms coeff_zero
#print axioms small_mass

end Cyclic.Sharp.Lower
