import U3DescentRead

/-! Chart control on the image of the common orbit. The coordinate
rᵢ + τ need not lie in a fundamental unit interval. Its two redundant
summands lock the representative whenever the displacement is small. -/
noncomputable section
namespace Cyclic.U3.Guess
open Coord
set_option autoImplicit false

variable {d p : ℕ}

structure Chart (ρ : ℝ) (x y : H (dim d)) : Prop where
  nonneg : 0 ≤ ρ
  clock : |y.s (clk d) - x.s (clk d)| ≤ ρ
  left : ∀ i, |y.s (pos 1 i) - x.s (pos 1 i)| ≤ ρ
  clock_bound : |y.s (clk d)| ≤ 1
  left_bound : ∀ i, |x.s (pos 1 i)| ≤ 1
  horizontal : ∀ i, Near ρ (x.t i) (y.t i)
  central : ∀ i, Near (3*ρ) (x.z i) (y.z i)

lemma mix_bound {τ : ℝ} {r : Vec d} (ht : |τ| ≤ 1) (hr : ∀ i, |r i| ≤ 1)
    (j : Fin (dim d)) : |mix r τ j| ≤ 2 := by
  apply cases_slot _ _ j
  · rw [mix_clk]; linarith
  · intro k i
    fin_cases k
    · simp
      exact (abs_add_le _ _).trans (by linarith [hr i])
    · simp; linarith [hr i]
    · simp; linarith

lemma mix_gap {τ τ' ρ : ℝ} {r r' : Vec d}
    (ht : |τ'-τ| ≤ ρ) (hr : ∀ i, |r' i-r i| ≤ ρ)
    (j : Fin (dim d)) : |mix r' τ' j - mix r τ j| ≤ 2*ρ := by
  have hp := (abs_nonneg _).trans ht
  apply cases_slot _ _ j
  · rw [mix_clk,mix_clk]; linarith
  · intro k i
    fin_cases k
    · simp
      rw [show r' i+τ'-(r i+τ) = (r' i-r i)+(τ'-τ) by ring]
      exact (abs_add_le _ _).trans (by linarith [hr i])
    · simp; linarith [hr i]
    · simp; linarith

theorem chart {C : ℝ} {α r r' : Vec d} {τ τ' : ℝ} {b : H (dim d)}
    (h : (b * point C α r τ).EquivMod (point C α r' τ')) (hb : ‖b‖ < 1/16)
    (ht : |τ'-τ| ≤ 7/8) (hr : ∀ i, |r' i - r i| ≤ 7/8)
    (hx : |τ| ≤ 1) (hy : |τ'| ≤ 1) (hu : ∀ i, |r i| ≤ 1) :
    Chart ‖b‖ (point C α r τ) (point C α r' τ') := by
  have ht' := close_s h (clk d) hb (by simpa using ht)
  have hr' (i : Fin d) := close_s h (pos 1 i) hb (by simpa using hr i)
  refine ⟨b.nonneg,ht',hr',by simpa using hy,fun i => by simpa using hu i,close_t h,?_⟩
  simp only [point_s,mix_clk,mix_one] at ht' hr'
  intro i
  exact close_z h i hb (mix_gap ht' hr' i) (mix_bound hx hu i)

def Quarter (D : Finset (ZMod p)) (β : Vec d) (s : Fin d → ℤ) (lo : Vec d) :=
  ∀ a ∈ D, ∀ i, reduced β s a i ∈ Set.Ico (lo i) (lo i + 1/4)

variable [NeZero p]

theorem site_chart {C : ℝ} {α β lo : Vec d} {s : Fin d → ℤ}
    {D : Finset (ZMod p)} (hq : Quarter D β s lo) {a a' y y' : ZMod p}
    (ha : a ∈ D) (ha' : a' ∈ D) (hy : Gowers.cutoff y ≠ 0 ∨ Gowers.cutoff y' ≠ 0)
    {b : H (dim d)} (he : (b * site C α β s a y).EquivMod (site C α β s a' y'))
    (hb : ‖b‖ < 1/16) : Chart ‖b‖ (site C α β s a y) (site C α β s a' y') := by
  obtain ⟨ht₀,ht₁⟩ := clock_range y
  obtain ⟨hu₀,hu₁⟩ := clock_range y'
  apply chart he hb
  · rw [abs_le]
    rcases hy with hy|hy
    · obtain ⟨h₁,h₂⟩ := clock_inside y hy
      constructor <;> linarith
    · obtain ⟨h₁,h₂⟩ := clock_inside y' hy
      constructor <;> linarith
  · intro i
    obtain ⟨h₁,h₂⟩ := hq a ha i
    obtain ⟨h₃,h₄⟩ := hq a' ha' i
    rw [abs_le]; constructor <;> linarith
  · rw [abs_of_nonneg ht₀]; exact ht₁.le
  · rw [abs_of_nonneg hu₀]; exact hu₁.le
  · intro i
    obtain ⟨h₀,h₁⟩ := reduced_range β s a i
    rw [abs_of_nonneg h₀]
    exact h₁.le

#print axioms chart
#print axioms site_chart

end Cyclic.U3.Guess
