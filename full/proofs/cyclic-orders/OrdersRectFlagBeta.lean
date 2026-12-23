import OrdersPartnersFlagDefs
import GowersCS

/-! A finite frequency grid for each slot. The base slot contains
the compensating product of all the other factors. Giving it its own
independent coordinate as well is harmless, since that factor cancels.
The remaining base phase carries the arbitrary external tilt. -/
noncomputable section
namespace Cyclic.Orders.Flag.Coherence
open Finset
open Sharp (Z Grid phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {m M B : ℕ} {W I : Type} [Fintype W] [Fintype I]

lemma expect_slots [DecidableEq W] (F : W → I → ℂ) :
    (𝔼 b : W → I, ∏ u, F u (b u)) = ∏ u, 𝔼 i, F u i := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum,prod_const,
    card_univ,Fintype.card_fun,Nat.cast_pow]

variable [NeZero M]

def couple (o : W) (θ : Grid M m) (β : W → Grid M m) (w : W) (v : Z m) : ℂ :=
  phase v (β w) * if w = o then phase v θ * ∏ j, conj (phase v (β j)) else 1

def weight (D : W → Z m) (β : W → Grid M m) : ℂ :=
  ∏ w, conj (phase (D w) (β w))

lemma norm_couple (o : W) (θ : Grid M m) (β : W → Grid M m) (w : W) (v : Z m) :
    ‖couple o θ β w v‖ = 1 := by
  unfold couple
  split <;> simp [norm_prod]

lemma norm_weight (D : W → Z m) (β : W → Grid M m) : ‖weight D β‖ = 1 := by
  simp [weight,norm_prod]

lemma coupled (o : W) (θ : Grid M m) (β : W → Grid M m) (v D : W → Z m) :
    weight D β * (∏ w, couple o θ β w (v w)) =
      phase (v o) θ * ∏ w, phase (v w - v o - D w) (β w) := by
  simp only [couple,weight,prod_mul_distrib,Sharp.phase_sub_left]
  rw [prod_ite_eq' _ o]
  simp only [mem_univ,if_true]
  ring

def coherent (o : W) (v D : W → Z m) := ∀ w, v w - v o = D w

lemma orthogonal [DecidableEq W] (o : W) (θ : Grid M m) (v D : W → Z m)
    (hv : ∀ w i, (v w i).natAbs ≤ B) (hD : ∀ w i, (D w i).natAbs ≤ B) (hM : 4*B < M) :
    (𝔼 β : W → Grid M m, weight D β * (∏ w, couple o θ β w (v w))) =
      if coherent o v D then phase (v o) θ else 0 := by
  have h (w : W) : ∀ i, ((v w - v o - D w) i).natAbs < M := by
    intro i
    simp only [Pi.sub_apply]
    exact (Int.natAbs_sub_le _ _).trans_lt
      ((Nat.add_le_add ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hv w i) (hv o i)))
        (hD w i)).trans_lt (by omega))
  simp only [coupled,←mul_expect]
  rw [expect_slots (fun w y => phase (v w - v o - D w) y)]
  simp only [fun w => phase_orth (h w),sub_eq_zero]
  by_cases hc : coherent o v D
  · rw [if_pos hc,prod_eq_one (fun i _ => if_pos (hc i)),mul_one]
  · rw [if_neg hc]
    unfold coherent at hc
    push Not at hc
    obtain ⟨j,hj⟩ := hc
    rw [prod_eq_zero (mem_univ j) (if_neg hj),mul_zero]

#print axioms orthogonal
end Cyclic.Orders.Flag.Coherence
end
