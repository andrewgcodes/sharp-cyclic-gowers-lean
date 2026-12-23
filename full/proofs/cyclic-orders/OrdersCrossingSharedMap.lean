import OrdersCrossingCornerChange

/-! Transfer control from one table to another by a
uniform comparison of entries. The dimension, least period
and coordinate height are unchanged. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
variable {p r m J D n b : ℕ} {I : Type}
variable {P : X p (r+2) → I → ℂ} {s : History p} {g : X p (r+2) → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
open Cyclic.Orders.Flag.Removal (masked)
variable {K : Type} {Q : X p (r+2) → K → ℂ} [Fact (Nat.Prime p)]


theorem Shared.map (h : Shared P s m J D n)
    (he : ∀ (x y : X p (r+2)) (δ : ℝ), 0 ≤ δ →
      (∀ i, ‖P x i - P y i‖ ≤ δ) → ∀ k, ‖Q x k - Q y k‖ ≤ (2:ℝ)^b * δ) :
    Shared Q s m J D (b+n) := by
  intro a z N _ t q
  obtain ⟨e,hle,G,hk,hG,u,hu,hi,hL⟩ := h a z t q
  refine ⟨e,hle,G,hk,hG,u,hu,hi,?_⟩
  intro x y
  obtain ⟨hf,hv⟩ := hL x y
  have hd := G.dist_nonneg (G.orbit u x) (G.orbit u y)
  refine ⟨hf.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left n b)) hd),?_⟩
  refine pull_mono s ?_ hv
  intro v w hclose k
  rcases (abs_nonneg (cutoff (x-t))).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
    exact mul_nonneg (by positivity) hd
  rw [pow_add,mul_assoc,mul_comm |cutoff (x-t)|,← le_div_iff₀ hz,mul_div_assoc]
  refine he v w _ (div_nonneg (mul_nonneg (by positivity) hd) hz.le) ?_ k
  intro i
  rw [le_div_iff₀ hz,mul_comm]
  exact hclose i

theorem Shared.enlarge {D' n' : ℕ} (h : Shared P s m J D n) (hD : D ≤ D') (hn : n ≤ n') :
    Shared P s m J D' n' := by
  intro a z N _ t q
  obtain ⟨e,hle,G,hk,hG,u,hu,hi,hL⟩ := h a z t q
  refine ⟨e,hle.trans hD,G,hk,hG,u,hu,hi,?_⟩
  intro x y
  obtain ⟨hf,hv⟩ := hL x y
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
    (G.dist_nonneg (G.orbit u x) (G.orbit u y))
  exact ⟨hf.trans hm,pull_mono s (fun _ _ hs i => (hs i).trans hm) hv⟩

#print axioms Shared.map
#print axioms Shared.enlarge

end Cyclic.Orders.Joint.Crossing
end
