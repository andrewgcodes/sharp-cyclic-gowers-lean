import OrdersControlNearFourDefs

/-! The same orbit controls the cutoff and the original distance
weighted by the cutoff, even at the edge of the block. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

variable {d D : ℕ} {G : Model d} {J : Model D} {B L : ℝ}

private lemma test_distance (hB : 0 ≤ B) (y : Vec d) :
    G.Decoder 1 B (fun x => (min 1 (B * G.dist x y) : ℝ)) := by
  have pos (x) : 0 ≤ min 1 (B * G.dist x y) :=
    le_min zero_le_one (mul_nonneg hB (G.dist_nonneg x y))
  have hh (x z) : min 1 (B * G.dist x y) ≤ B * G.dist x z + min 1 (B * G.dist z y) := by
    rw [min_def 1 (B * G.dist z y)]
    split
    · exact (min_le_left ..).trans (le_add_of_nonneg_left (mul_nonneg hB (G.dist_nonneg _ _)))
    rw [← mul_add]
    exact (min_le_right ..).trans (mul_le_mul_of_nonneg_left (G.dist_triangle _ _ _) hB)
  constructor
  · intro x
    rw [Complex.norm_real,Real.norm_of_nonneg (pos x)]
    exact min_le_left ..
  intro x z
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.mpr (hh x z),sub_le_iff_le_add.mpr (by
    rw [G.dist_symm x z]; exact hh z x)⟩

namespace BlockReads

variable {N p q : ℕ} [NeZero N] {u : ZMod p → Vec d}
  {t : ZMod N} {g : Vec D} (h : BlockReads G J B L u t q g)
include h

theorem metric (hB : 0 ≤ B) (x y : ZMod N) :
    |Gowers.cutoff (x-t)| *
      min 1 (B * G.dist (u (blockIndex p t q x)) (u (blockIndex p t q y))) ≤
        L * J.dist (J.orbit g x) (J.orbit g y) := by
  obtain ⟨F,hF,he⟩ := h (test_distance (G := G) hB (u (blockIndex p t q y)))
  have h' := hF.2 (J.orbit g x) (J.orbit g y)
  rw [he,he] at h'
  have hp := le_min zero_le_one (mul_nonneg hB
    (G.dist_nonneg (u (blockIndex p t q x)) (u (blockIndex p t q y))))
  simp only [blockIndex] at hp h' ⊢
  simpa only [Gowers.pullTest,Gowers.atBlock,G.dist_self,mul_zero,min_eq_right zero_le_one,
    Complex.ofReal_zero,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hp] using h'

theorem cutoff (hB : 0 ≤ B) (x y : ZMod N) :
    |Gowers.cutoff (x-t) - Gowers.cutoff (y-t)| ≤
      L * J.dist (J.orbit g x) (J.orbit g y) := by
  have hc : G.Decoder 1 B (fun _ => 1) := by
    refine ⟨fun _ => by simp,fun x y => ?_⟩
    simpa using mul_nonneg hB (G.dist_nonneg x y)
  obtain ⟨F,hF,he⟩ := h hc
  have h' := hF.2 (J.orbit g x) (J.orbit g y)
  rw [he,he] at h'
  simpa only [Gowers.pullTest,Gowers.atBlock,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] using h'

#print axioms metric
#print axioms cutoff
end BlockReads
end Cyclic.Orders.NearFour
end
