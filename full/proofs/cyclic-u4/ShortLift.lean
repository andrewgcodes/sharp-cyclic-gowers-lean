import ShortLiftScalar

/-! §9. Common-length linear lifts. The rank bound here is polynomial
in the bit parameter, without the optional rank-sharpening argument. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Short.Lift
open Cube Individual
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
variable {n p d e m : ℕ}

theorem pad_lifts (hd : d ≤ m) (z : H → Fin d → ℚ) (A : (Fin d → ℚ) →ₗ[ℚ] V)
    (h0 : z 0 = 0) {L : ℚ} (hL : 0 ≤ L) (hb : ∀ x i, |z x i| ≤ L)
    (hi : ∀ x y i, ∃ a : ℤ, defect z x y i = (a : ℚ)) :
    ∃ (z' : H → Fin m → ℚ) (A' : (Fin m → ℚ) →ₗ[ℚ] V),
      z' 0 = 0 ∧ (∀ x i, |z' x i| ≤ L) ∧
      (∀ x y i, ∃ a : ℤ, defect z' x y i = (a : ℚ)) ∧
      len (defects z') ≤ len (defects z) ∧ ∀ x, A' (z' x) = A (z x) := by
  let i := Fin.castLEEmb hd
  let z' := fun x => Function.extend i (z x) (fun _ => 0)
  have hin (x j) : z' x (i j) = z x j := i.injective.extend_apply _ _ _
  have hoff (x j) (hj : j ∉ Set.range i) : z' x j = 0 := Function.extend_apply' _ _ _ hj
  have he (x y j) : defect z' x y (i j) = defect z x y j := by
    simp [defect,hin]
  have he' (x y j) (hj : j ∉ Set.range i) : defect z' x y j = 0 := by
    simp [defect,fun a => hoff a j hj]
  refine ⟨z',A.comp (LinearMap.funLeft ℚ ℚ i),?_,?_,?_,?_,?_⟩
  · funext j
    by_cases hj : j ∈ Set.range i
    · obtain ⟨j,rfl⟩ := hj
      rw [hin,h0]
      rfl
    · exact hoff _ j hj
  · intro x j
    by_cases hj : j ∈ Set.range i
    · obtain ⟨j,rfl⟩ := hj
      rw [hin]
      exact hb x j
    · rwa [hoff _ _ hj,abs_zero]
  · intro x y j
    by_cases hj : j ∈ Set.range i
    · obtain ⟨j,rfl⟩ := hj
      rw [he]
      exact hi x y j
    · exact ⟨0,by rw [he' _ _ _ hj,Int.cast_zero]⟩
  · apply defect_size_mono
    intro a b c d heq
    funext j
    by_cases hj : j ∈ Set.range i
    · obtain ⟨j,rfl⟩ := hj
      rw [he,he,heq]
    · rw [he' _ _ _ hj,he' _ _ _ hj]
  · intro x
    exact congrArg A (funext (hin x) : (LinearMap.funLeft ℚ ℚ i) (z' x) = z x)

theorem linear_lifts_padded (hn : 2 ≤ n) (hp : Nat.Prime p) (hlarge : 2^(n^50) < p)
    (hann : ∀ x : H, p^e • x = 0) (f : H → V) (hf : len (defects f) ≤ (2:ℝ)^n) :
    ∃ (z : H → Fin (n^700000) → ℚ) (A : (Fin (n^700000) → ℚ) →ₗ[ℚ] V) (t : H → V),
      z 0 = 0 ∧ (∀ x i, |z x i| ≤ (2:ℚ)^(n^5000000)) ∧
      (∀ x y i, ∃ a : ℤ, defect z x y i = (a : ℚ)) ∧
      (∀ x i, ∃ a : ℤ, (p^e : ℕ) • z x i = (a : ℚ)) ∧
      len (values t) ≤ (2:ℝ)^(2000000*n) ∧ len (defects z) ≤ (2:ℝ)^(2000000*n) ∧
      ∀ x, f x = A (z x) + t x := by
  obtain ⟨d,hd,z,A,t,h0,hb,hi,_,ht,hz,he⟩ := linear_lifts hn hp hlarge hann f hf
  obtain ⟨z',A',hz',hb',hi',hc,he'⟩ := pad_lifts hd z A h0 (by positivity) hb hi
  exact ⟨z',A',t,hz',hb',hi',lift_integral hann z' hi',ht,hc.trans hz,
    fun x => by rw [he,he']⟩

/-- A rational-linear readout of rational lifts is the restriction
of a real linear functional on the real coordinate space. -/
theorem real_readout (A : (Fin d → ℚ) →ₗ[ℚ] ℝ) :
    ∃ L : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ x, A x = L (fun i => (x i : ℝ)) := by
  refine ⟨Fintype.linearCombination ℝ (fun i => A (Pi.single i 1)),?_⟩
  intro x
  have he : (∑ i, x i • (Pi.single i (1 : ℚ) : Fin d → ℚ)) = x := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]
  rw [Fintype.linearCombination_apply]
  exact (congrArg A he).symm.trans (by simp only [map_sum,map_smul,Rat.cast_smul_eq_qsmul])

#print axioms weighted_lifts
#print axioms linear_lifts
#print axioms linear_lifts_padded
#print axioms real_readout

end Cyclic.Short.Lift
end
