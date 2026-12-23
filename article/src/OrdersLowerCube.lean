import OrdersLowerTime
import OrdersPartnersLowerPhase
import OrdersShortLower
import SharpDescentCube

/-! Each translated monomial contributes one affine factor per
occupied block on the centered window. Its coefficient has the
complementary weight, so the whole expression has degree ≤ m + 1. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance Finset
open Sharp.Obstruction (centered rounded argument_poly)
open Sharp.Vertical (realZ)
open Cyclic.Coord.BoolPoly (grading const)
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r p n : ℕ}

lemma cancel_alternating {f : Vertex n → ℝ} {k : ℕ} (hf : BoolPoly k f) (hk : k < n) :
    ∏ w, Gowers.twist w.card (Gowers.e (f w)) = 1 := by
  have hz := hf.alternating hk
  simp only [pow_add, mul_assoc, ← mul_sum] at hz
  have hg := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  simp only [Sharp.Lower.twist_e,pow_add,show (-1:ℝ)^4 = 1 by norm_num,one_mul,
    ← Sharp.Lower.e_sum,hg]
  simp [Gowers.e]

lemma eval_entry_poly (α : Label m r) {a : Vertex n → Vec (m*r)}
    (ha : ∀ i, BoolPoly 1 (fun w => a w i)) :
    BoolPoly (support α).card (fun w => entry (a w) (botLabel m r) α) := by
  have h : Subface (botLabel m r) α := by simp [Subface]
  simp only [entry_prod h,support_bot,sdiff_empty]
  suffices ∀ S : Finset (Fin m), S ⊆ support α →
      BoolPoly S.card (fun w => ∏ i ∈ S, factor (a w) i (botLabel m r i) (α i)) from
    this _ (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp only [prod_empty]; exact const _
  | @insert i S hi ih =>
    intro hs
    obtain ⟨j,hj⟩ := factor_deleted (β := botLabel m r) (α := α) (i := i)
      (by rw [support_bot,sdiff_empty]; exact hs (mem_insert_self _ _))
    simp only [card_insert_of_notMem hi,prod_insert hi,hj,Nat.add_comm S.card 1]
    exact (ha (idx i j)).mul (ih (Subset.trans (subset_insert _ _) hs))

lemma eval_cube_poly {x : Vertex n → Vec (dim m r)} (hx : (model m r).Cube x)
    (hc : ∀ w i, |centered (time m r (x w)) i| < 1/4) :
    BoolPoly (m+1) (fun w =>
      eval (read m r (x w)).c (-(realZ (rounded (time m r (x w)))))) := by
  have h (s : Slot m r) : BoolPoly (wt s) (fun w => get (read m r (x w)) s) := by
    simp only [read_get,← model_weight]
    exact hx.boolPoly _
  have ha (i : Fin (m*r)) : BoolPoly 1 (fun w => time m r (x w) i) := h (.time i)
  unfold eval shift
  apply (grading n).sum
  intro α _
  have he := (h (.coeff α)).mul
    (eval_entry_poly α (argument_poly (a := fun w => time m r (x w)) ha hc))
  rw [wt,Nat.sub_add_cancel ((support_le α).trans (Nat.le_succ m))] at he
  exact he

theorem phase_cube_mod {x : Vertex (m+2) → Vec (dim m r)} (hx : (model m r).CubeMod x)
    (hc : ∀ w i, |centered (time m r (x w)) i| < 1/4) :
    ∏ w, Gowers.twist w.card (phase m r (x w)) = 1 := by
  obtain ⟨c,hc',he⟩ := hx
  have hb (w : Vertex (m+2)) (i : Fin (m*r)) : |centered (time m r (c w)) i| < 1/4 := by
    rw [centered_equiv (he w)]
    exact hc w i
  simp only [← fun w => phase_equiv (he w)]
  exact cancel_alternating (eval_cube_poly hc' hb) (Nat.lt_succ_self _)

variable [NeZero p]

theorem signal_norm (u : Cycle (model m r) p) (x : ZMod p) : ‖signal m r u x‖ = 1 :=
  phase_norm m r _

theorem signal_lower (hp : Odd p) (u : Cycle (model m r) p) :
    (1/4:ℝ)^(m*r) ≤ Gowers.U (m+2) (signal m r u) := by
  apply window_lower (by omega) hp _ (time_velocity u)
  intro h x hc
  apply phase_cube_mod (x := fun w => u.rep (Gowers.vertex h x w)) (u.polynomial (m+2) x h)
  intro w i
  rw [time_rep]
  exact hc w i

#print axioms eval_cube_poly
#print axioms phase_cube_mod
#print axioms signal_norm
#print axioms signal_lower
end Cyclic.Orders.Nil.Lower
end
