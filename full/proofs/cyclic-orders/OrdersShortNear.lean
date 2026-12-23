import OrdersShortNearTail

/-! Near-sharp uniform scalar estimates. The dimension threshold
precedes the choice of alphabet, law and probes. One common constant
controls the maximum tail and its fourth moment. -/
noncomputable section
namespace Cyclic.Orders.Near
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k d : ℕ} {ε : ℝ} {Ω H : Type} [Fintype Ω] [Fintype H]

theorem maximum_bounds (k : ℕ) (he : 0 < ε) :
    ∃ d₀ : ℕ, k+1 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C : ℕ, 1 ≤ C ∧ (Wide k d →
      ∀ {Ω H : Type} [Fintype Ω] [Fintype H] (ν : Law Ω)
      (X : Word d → Ω → H) (Z : Word d → H → ℝ), Star ν X →
      (𝔼 w, ν.avg (fun x => Z w (X w x)^2)) ≤ 1 →
      (∀ x, 0 < ν.mass x → low (k+1) (fun w => Z w (X w x))) →
      (∀ t : ℝ, 0 ≤ t → tail ν X Z ((C:ℝ)*(1+t)^(((k:ℝ)+ε)/2)) ≤ Real.exp (-t)) ∧
        ν.avg (fun x => maximum X Z x ^ 4) ≤ (C:ℝ)) := by
  obtain ⟨d₀,hd₀,hlarge⟩ := Scale.large_dimension k he
  refine ⟨d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨hr,hb⟩ := hlarge d hd
  obtain ⟨A,hA,ht⟩ := tail_scale k d he hr hb
  obtain ⟨C,hC⟩ := exists_nat_gt (max (A:ℝ) ((A:ℝ)^4 + ∑' j, Scalar.cost A ⌈Scale.exponent k ε⌉₊ j))
  have hAC := le_of_max_le_left hC.le
  refine ⟨C,hA.trans (Nat.cast_le.mp hAC),?_⟩
  intro hw Ω H _ _ ν X Z h hs hl
  have hh := ht hw ν X Z h hs hl
  constructor
  · intro t ht₀
    exact (tail_mono ν X Z (mul_le_mul_of_nonneg_right hAC
      (Real.rpow_nonneg (add_nonneg zero_le_one ht₀) _))).trans (hh t ht₀)
  · refine (fourth_real (Scale.exponent_pos k he) hA ν (maximum X Z) ?_).trans
      (le_of_max_le_right hC.le)
    intro t ht₀
    rw [← tail_maximum]
    exact hh t ht₀

theorem scalar_bounds_large (k : ℕ) (he : 0 < ε) :
    ∃ d₀ : ℕ, k+1 ≤ d₀ ∧ ∀ d ≥ d₀, ∃ C : ℕ, 1 ≤ C ∧ (Wide k d →
      ∀ {Ω H : Type} [Fintype Ω] [Fintype H] (ν : Law Ω)
      (X : Word d → Ω → H) (Z : Word d → H → ℝ), Star ν X →
      (𝔼 w, ν.avg (fun x => Z w (X w x)^2)) ≤ 1 →
      (∀ x, 0 < ν.mass x → low (k+1) (fun w => Z w (X w x))) →
      ∀ w, (∀ t : ℝ, 0 ≤ t → ν.probability (fun x =>
          (C:ℝ)*(1+t)^(((k:ℝ)+ε)/2) < |Z w (X w x)|) ≤ Real.exp (-t)) ∧
        ν.avg (fun x => Z w (X w x)^4) ≤ (C:ℝ)) := by
  obtain ⟨d₀,hd₀,hmax⟩ := maximum_bounds k he
  refine ⟨d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨C,hC,hs⟩ := hmax d hd
  refine ⟨C,hC,?_⟩
  intro hw Ω H _ _ ν X Z h hi hl w
  obtain ⟨ht,h₄⟩ := hs hw ν X Z h hi hl
  constructor
  · intro t h₀
    exact (ν.probability_mono (fun _ hx => ⟨w,hx⟩)).trans (ht t h₀)
  · refine (ν.avg_mono ?_).trans h₄
    intro x _
    have h' := pow_le_pow_left₀ (abs_nonneg _) (le_maximum X Z w x) 4
    simpa only [Even.pow_abs (show Even 4 by decide)] using h'

theorem scalar_bounds (k : ℕ) (he : 0 < ε) :
    ∃ d : ℕ, k+1 ≤ d ∧ ∃ C : ℕ, 1 ≤ C ∧ (Wide k d →
      ∀ {Ω H : Type} [Fintype Ω] [Fintype H] (ν : Law Ω)
      (X : Word d → Ω → H) (Z : Word d → H → ℝ), Star ν X →
      (𝔼 w, ν.avg (fun x => Z w (X w x)^2)) ≤ 1 →
      (∀ x, 0 < ν.mass x → low (k+1) (fun w => Z w (X w x))) →
      ∀ w, (∀ t : ℝ, 0 ≤ t → ν.probability (fun x =>
          (C:ℝ)*(1+t)^(((k:ℝ)+ε)/2) < |Z w (X w x)|) ≤ Real.exp (-t)) ∧
        ν.avg (fun x => Z w (X w x)^4) ≤ (C:ℝ)) := by
  obtain ⟨d,hd,h⟩ := scalar_bounds_large k he
  exact ⟨d,hd,h d le_rfl⟩

#print axioms maximum_bounds
#print axioms scalar_bounds_large
#print axioms scalar_bounds
end Cyclic.Orders.Near
end
