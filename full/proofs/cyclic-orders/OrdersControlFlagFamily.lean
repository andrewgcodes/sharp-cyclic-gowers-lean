import OrdersControlFlagAverage

/-! The horizontal and predictor circles use the same fixed model
as the translation coefficients. Every member is an integer curve. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Nil Nil.Bin
open Sharp (eps)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Mask
open Agreement.Multi (flat)
open Quant (Coeff Whole)
abbrev Family (r m k : ℕ) := Fin m ⊕ Fin k ⊕ Label r m

variable {p m k n r : ℕ} [NeZero p]
  {U : Fin m → ZMod p} {j : ZMod p → ℝ}
  {u : ZMod p → Sharp.Z m} {γ : Fin k → ZMod p}
  {V D : Finset (Sharp.Z m)} {ρ : ZMod p → Sharp.Z m → ℝ}
  {w : ZMod p → ℝ} {C : Vec m → ℝ} {α : ↥V → ℂ}

variable {J E : Coeff (flat m r)} {K R δ : ℝ}

omit [NeZero p] in
def family (U : Fin m → ZMod p) (γ : Fin k → ZMod p) (a : ZMod p)
    (J : Coeff (flat m r)) : Family r m k → ℤ → RawVec r
  | .inl i => fun n => point (fun _ => path U a n i) 0
  | .inr (.inl i) => fun n => point (fun _ => path γ a n i) 0
  | .inr (.inr i) => fun n => piece J i (path U a n)

omit [NeZero p] in
lemma family_curve (a : ZMod p) (i : Family r m k) :
    (M r).Curve (family U γ a J i) := by
  rcases i with i | (i | i)
  · exact test_curve U a i
  · exact test_curve γ a i
  · exact portion_curve (path_curve U a) J i

def cost (r : ℕ) (R : ℝ) := 4*R + 8*((R^r+R)*size r R)

lemma cost_four (r : ℕ) (hR : 1 ≤ R) : 4 ≤ cost r R := by
  unfold cost size
  exact le_trans (by linarith : 4 ≤ 4*R) (le_add_of_nonneg_right (by positivity))

lemma family_gap (hr : 1 ≤ r) (hK : 1 ≤ K) (hk : StepControl r K)
    (hR : (2:ℝ)^n ≤ R) (hrR : (r:ℝ)+1 ≤ R) (hmR : (m:ℝ)+1 ≤ R)
    (hJ : Whole (flat m r) J) (hE : ∀ i, |E i| ≤ 1)
    (hc : ∀ z, C z = Quant.read (flat m r) E z + Quant.read (flat m r) J z)
    (hj : Patch U ((2:ℝ)^n) j) (h : Predictor n u γ V ρ w D) (ha : ∀ v, ‖α v‖ = 1)
    (a x y : ZMod p) (hd : 0 ≤ δ)
    (hclose : ∀ i, (M r).dist (family U γ a J i x.val) (family U γ a J i y.val) ≤ δ) :
    ‖mask U j ρ C α (x+a) - mask U j ρ C α (y+a)‖ ≤ cost r R * (K*δ) := by
  have h₁ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hR
  have hd' := mul_nonneg (zero_le_one.trans hK) hd
  by_cases hs : K*δ < 1/2
  · have hv := torus_gap U a x y hr hk hd' hs (fun i => hclose (.inl i))
    have hw := torus_gap γ a x y hr hk hd' hs (fun i => hclose (.inr (.inl i)))
    have hmass : 0 ≤ 8*((R^r+R)*size r R*(K*δ)) := by unfold size;positivity
    refine (mask_difference h ha hj hd' hw hv hmass ?_).trans ?_
    · intro hdir v
      have hh (z : ZMod p) := (arg_bound (U := U) h v z).trans
        (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 2))
      exact phase_gap h₁ hrR hmR hk hd' hs hJ hE hc (arg_int U x a _) (arg_int U y a _)
        (hh _) (hh _) (by simpa only [arg,add_sub_add_right_eq_sub] using! hdir)
        (fun i => hclose (.inr (.inr i)))
    unfold cost
    rw [add_mul (4*R),mul_assoc 8]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hd') le_rfl
  have hh : 2 ≤ cost r R * (K * δ) :=
    le_trans (by norm_num : (2:ℝ) ≤ 4*(1/2)) (mul_le_mul (cost_four r h₁)
      (le_of_not_gt hs) (by norm_num) (by linarith [cost_four r h₁]))
  exact (norm_sub_le_of_le (mask_norm h ha hj _) (mask_norm h ha hj _)).trans
    (by norm_num; exact hh)

#print axioms family_gap
end Mask
end Cyclic.Orders.Flag
end
