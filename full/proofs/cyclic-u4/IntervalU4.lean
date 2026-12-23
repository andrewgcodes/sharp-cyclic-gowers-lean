import IntervalU4Defs
import Theorem11

/-! The normalized interval corollary of Theorem 1.1, with ambient
period 8N. Both quotient metrics and height conventions are retained. -/
noncomputable section
namespace Cyclic
open Coord
open scoped NNReal BigOperators
set_option autoImplicit false

theorem interval_U4 :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ≤ Interval.U 4 f →
        ∃ d : ℕ, (d : ℝ) ≤ C * (Real.logb 2 (2/δ))^C ∧
          ∃ G : Coord.Model d, G.Realized ∧
            ∃ g : G.Point, g ^ (8*N) ∈ G.lattice ∧
              ∃ F : G.Space → ℂ, ∃ A L : ℝ≥0, A + L ≤ 1 ∧
                (∀ x, ‖F x‖ ≤ A) ∧ LipschitzWith L F ∧ G.WordLipschitz L F ∧
                (δ/2)^C ≤ ‖𝔼 n, f n * F (QuotientGroup.mk (g ^ n.val))‖ := by
  obtain ⟨C,hC,h⟩ := theorem_1_1
  let D := C*4^C + 4*C
  have hD : 4*C ≤ D := Nat.le_add_left _ _
  refine ⟨D,by omega,?_⟩
  intro N _ δ hδ hu f hf h4
  obtain ⟨d,hd,G,hG,g,hg,F,A,L,hs,hf',hl,hw,hc⟩ :=
    h (8*N) (δ/8) (by positivity) (by linarith) _ (Interval.extend_bound hf) (Interval.lower hδ h4)
  refine ⟨d,?_,G,hG,g,hg,F,A,L,hs,hf',hl,hw,?_⟩
  · obtain ⟨h1,hlog⟩ := Interval.log_bound hδ hu
    have h' : (C:ℝ) * 4^C ≤ D := by exact_mod_cast (Nat.le_add_right (C*4^C) (4*C))
    have h2 := (Interval.log_bound (δ := δ/8) (by positivity) (by linarith)).1
    refine hd.trans ?_
    calc
      _ ≤ C * (4 * Real.logb 2 (2/δ))^C := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans h2) hlog _) (Nat.cast_nonneg _)
      _ = ((C:ℝ)*4^C) * Real.logb 2 (2/δ)^C := by rw [mul_pow,← mul_assoc]
      _ ≤ _ := mul_le_mul h' (pow_le_pow_right₀ h1 (by omega))
        (pow_nonneg (zero_le_one.trans h1) _) (Nat.cast_nonneg _)
  have he := Interval.extend_corr f (fun x => F (QuotientGroup.mk (g ^ x.val)))
  have hv (x : ZMod N) : (x.val : ZMod (8*N)).val = x.val :=
    ZMod.val_natCast_of_lt (by have := x.val_lt; omega)
  simp only [hv] at he
  exact (pow_le_pow_of_le_one (by positivity) (by linarith : δ/2 ≤ 1) hD).trans
    ((Interval.loss_bound hδ hu C).trans (hc.trans he))

#print axioms interval_U4
end Cyclic
