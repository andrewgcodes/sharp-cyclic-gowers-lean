import SharpDescentSignal
import SharpDescentPoly

/-! On an internal four-cube the product is exactly one. Outside the
internal event one factor vanishes. This removes cancellation before
taking the actual Haar integral. -/
noncomputable section
namespace Cyclic.Sharp.Lower
open MeasureTheory Coord UnitAddTorus Finset
open scoped ComplexConjugate
set_option autoImplicit false

variable {r b d : ℕ}

lemma e_sum {ι : Type} [Fintype ι] (g : ι → ℝ) :
    Gowers.e (∑ i, g i) = ∏ i, Gowers.e (g i) := by
  simp only [Gowers.e,Complex.ofReal_sum,mul_sum,Complex.exp_sum]

lemma fourier_lift (k : Z d) (x : Torus d) (y : Fin d → ℝ)
    (hy : ∀ i, (y i : UnitAddCircle) = x i) :
    mFourier k x = Gowers.e (∑ i, (k i:ℝ) * y i) := by
  rw [e_sum]
  change (∏ i, (fourier (k i) (x i) : ℂ)) = _
  apply prod_congr rfl
  intro i _
  rw [← hy i,fourier_coe_apply,Gowers.e,Complex.ofReal_one,div_one,Complex.ofReal_mul,
    Complex.ofReal_intCast,mul_assoc]

lemma twist_e (m : ℕ) (x : ℝ) :
    Gowers.twist m (Gowers.e x) = Gowers.e ((-1:ℝ)^(4+m)*x) := by
  rw [pow_add,show (-1:ℝ)^4 = 1 by norm_num,one_mul,Gowers.twist]
  rcases Nat.mod_two_eq_zero_or_one m with h|h
  · have he : Even m := Nat.even_iff.mpr h
    rw [if_pos h,he.neg_one_pow,one_mul]
  · have ho : Odd m := Nat.odd_iff.mpr h
    rw [if_neg (by omega),ho.neg_one_pow,neg_one_mul,Gowers.e_neg]

lemma cubic_cancel {g : Vertex 4 → ℝ} (hg : BoolPoly 3 g) :
    ∏ w, Gowers.twist w.card (Gowers.e (g w)) = 1 := by
  simp only [twist_e,← e_sum,hg.alternating (by decide : 3 < 4)]
  simp [Gowers.e]

theorem cube_internal (hb : 0 < b) (z : CubeArgs 4 (dim r))
    (ht : ∀ w, ∃ t : Pair r b, Gowers.vertex z.1 z.2 w ∈ tile t) :
    cubeFn 4 (exampleFn r b) z = 1 := by
  choose t h using ht
  have he (w : Vertex 4) :
      exampleFn r b (Gowers.vertex z.1 z.2 w) = Gowers.e (phaseLift z.1 z.2 t w) := by
    rw [exampleFn,signal_on hb (mem_univ _) (h w)]
    exact fourier_lift _ _ (fun i => lift z.1 z.2 i w) (fun i => coe_lift _ _ i w)
  simp only [cubeFn,Gowers.cube,he]
  exact cubic_cancel (cubic hb h)

theorem cube_values (hb : 0 < b) (z : CubeArgs 4 (dim r)) :
    cubeFn 4 (exampleFn r b) z = 1 ∨ cubeFn 4 (exampleFn r b) z = 0 := by
  by_cases h : ∀ w, ∃ t : Pair r b, Gowers.vertex z.1 z.2 w ∈ tile t
  · exact Or.inl (cube_internal hb z h)
  right
  push Not at h
  obtain ⟨w,hw⟩ := h
  have hz : exampleFn r b (Gowers.vertex z.1 z.2 w) = 0 :=
    signal_off (fun t _ => hw t)
  unfold cubeFn Gowers.cube
  exact prod_eq_zero (mem_univ w) (by simp only [hz,Gowers.twist_zero])

theorem cube_seed {M : ℕ} (hM : 0 < M) (z : CubeArgs 4 (dim r)) :
    (source r M).indicator (fun _ => (1:ℝ)) z ≤ (cubeFn 4 (exampleFn r (8*M)) z).re := by
  by_cases hz : z ∈ source r M
  · rw [Set.indicator_of_mem hz,cube_internal (by omega) _ (source_vertex hM hz)]
    simp
  rw [Set.indicator_of_notMem hz]
  rcases cube_values (b := 8*M) (by omega) z with h|h <;> simp [h]

#print axioms cube_internal
#print axioms cube_seed

end Cyclic.Sharp.Lower
