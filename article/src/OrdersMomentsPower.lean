import OrdersMomentsEvaluate

/-! Applying the common Boolean identity to all vertex powers, on the
same exceptional set, yields a formal equality with the recovered lift. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {e k : ℕ} {H J : Type} [AddCommGroup H]

def powerTerm (e : ℕ) (c : Params k ℝ) (u : Word k) :=
  evaluate e c (fun α => if supp α = u then (multi e α : ℝ) else 0)

lemma power_low (e : ℕ) (c : Params k ℝ) : low (e+1) (fun t => slot t c ^ e) := by
  refine ⟨powerTerm e c,?_,?_⟩
  · intro u hu
    unfold powerTerm evaluate
    apply sum_eq_zero
    intro q hq
    apply sum_eq_zero
    intro α hα
    have hd : degree α = q := (mem_piAntidiag.mp hα).1
    have hs := (supp_card α).trans_eq hd
    have hm : supp α ≠ u := fun h => by
      rw [h] at hs
      have := mem_range.mp hq
      omega
    simp only [if_neg hm,zero_mul]
  · intro t
    dsimp only
    rw [vertex_eval]
    unfold powerTerm evaluate
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro q _
    conv_rhs => rw [sum_comm]
    dsimp only
    apply sum_congr rfl
    intro α _
    rw [← sum_mul,vertexCoeff]
    simp

lemma matches_eval {w : Word k → J → ℤ} {f : H → J → ℝ} {c : Params k H}
    (h : Matches e w f c) (R : Word k → ℝ) (hr : low (e+1) R) (j : J) :
    (∑ t, (w t j : ℝ) * R t) =
    alt (fun t => f (slot t c) j * R t) := by
  have he := congrFun (h R hr) j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,castRow,sign] at he
  simp only [zsmul_eq_mul] at he
  unfold alt
  simp only [zsmul_eq_mul]
  calc
    _ = ∑ t, R t * (w t j : ℝ) := sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := he
    _ = _ := sum_congr rfl fun _ _ => by ring

def coordRead (j : J) : (J → ℤ) →+ ℝ where
  toFun x := x j
  map_zero' := by simp
  map_add' := by intros; simp

theorem power_identity {a : Multi k → J → ℤ} {w : Word k → J → ℤ} {f : H → J → ℝ}
    {c : Params k H} (ha : Represents e a w) (hm : Matches e w f c)
    (y : Params k ℝ) (j : J) :
    (e.factorial : ℝ) * evaluate e y (fun α => (a α j : ℝ)) =
      alt (fun t => f (slot t c) j * slot t y ^ e) :=
  (ha.eval (coordRead j) y).trans (matches_eval hm _ (power_low e y) j)

#print axioms power_identity
end Cyclic.Orders.Moments
end
