import OrdersReturn
import SharpGowersPeaks
import ControlPeriodTransfer

/-! The finite deduction in the projection step of the dimension paper.
The group H is the common grid on each axis. The labels take values in a
rational vector space, for instance the rationalization of a character
lattice. The hypothesis counts quadruples on every subset of each line.
This file does not assume a separately Freiman restriction or exact cubes. -/

noncomputable section
namespace Cyclic.Orders.Return
open Cube Sharp
set_option autoImplicit false

theorem rank_of_spectral_lines (J : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H V : Type} [AddCommGroup H] [Fintype H]
      [AddCommGroup V] [Module ℚ V] (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (D : Steps J H → Prop) (f : Steps J H → V), η / 4 ≤ pr D →
      (∀ i (e : H → Steps J H), Axis e i → ∀ S : H → Prop,
        (∀ t, S t → D (e t)) → (pr S * (η / 2)) ^ 4 ≤ pr (Quad S (f ∘ e))) →
      ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧
        (Module.finrank ℚ W : ℝ) ≤ C * Real.logb 2 (2 / η) ^ J ∧
        (η / 2) ^ C ≤ pr (fun x => D x ∧ f x ∈ W) := by
  obtain ⟨a, ha, rank⟩ := table_rank J
  let C := a * 12 ^ J + 12 * a
  have hC : 12 * a ≤ C := Nat.le_add_left _ _
  refine ⟨C, by omega, ?_⟩
  intro H V _ _ _ _ η hη hu D f hD hline
  obtain ⟨hL, n, hn, hsize, hlo, hhi⟩ := Control.Period.choose_scale hη hu
  have hsmall : eps n ≤ η / 4 := hlo.trans (by linarith)
  have lines : Lines n D f := by
    intro i e he l hl S hs hS
    have hηl : eps l ≤ η / 2 := (Select.eps_mono hl).trans (hsmall.trans (by linarith))
    have hp := Select.eps_pos l
    calc
      eps (8 * l) = (eps l * eps l) ^ 4 := by
        rw [← sq, ← pow_mul, Select.eps_pow]
        congr 1
        ring
      _ ≤ (pr S * (η / 2)) ^ 4 := by
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul hS hηl hp.le (hp.le.trans hS)) _
      _ ≤ _ := hline i e he S hs
  obtain ⟨W, hW, hd, hm⟩ := rank hn D f (hsmall.trans hD) lines
  refine ⟨W, hW, ?_, ?_⟩
  · have hd' : (Module.finrank ℚ W : ℝ) ≤ a * (n : ℝ) ^ J := by exact_mod_cast hd
    have hc : (a : ℝ) * 12 ^ J ≤ C := by
      exact_mod_cast (show a * 12 ^ J ≤ C from Nat.le_add_right _ _)
    rw [mul_comm _ (12 : ℝ)] at hsize
    refine hd'.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg n) hsize J) (Nat.cast_nonneg a)).trans ?_)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hL) _)
  · refine (pow_le_pow_of_le_one (by positivity : 0 ≤ η / 2) (by linarith) hC).trans ?_
    rw [pow_mul]
    have h : (η / 2) ^ 12 ≤ eps n := hhi
    refine (pow_le_pow_left₀ (by positivity) h a).trans ?_
    rw [Select.eps_pow, Nat.mul_comm n a]
    exact hm

#print axioms rank_of_spectral_lines
end Cyclic.Orders.Return
end
