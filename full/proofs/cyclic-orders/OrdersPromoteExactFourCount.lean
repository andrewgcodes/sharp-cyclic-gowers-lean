import OrdersPromoteExactFourCore
import Mathlib.Data.Nat.Log

/-! Floor of the binary logarithm of the minimum number of translates.
The floor is superadditive on products and vanishes exactly at one
translate for a nonempty set. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {X Y V W : Set G} {J : ℕ}

def covers (X V : Set G) (R : Finset G) : Prop :=
  ∀ x ∈ X, ∃ u ∈ R, x-u ∈ V

def number (X V : Set G) : ℕ := sInf {n | ∃ R, R.card ≤ n ∧ covers X V R}

def cost (X V : Set G) := Nat.log 2 (number X V)

lemma number_le {R : Finset G} (h : covers X V R) : number X V ≤ R.card :=
  Nat.sInf_le (s := {n | ∃ T, T.card ≤ n ∧ covers X V T}) ⟨R,le_rfl,h⟩

lemma optimal (hx : X.Finite) (hv : 0 ∈ V) :
    ∃ R : Finset G, R.card ≤ number X V ∧ covers X V R := by
  apply Nat.sInf_mem (s := {n | ∃ T, T.card ≤ n ∧ covers X V T})
  refine ⟨_,hx.toFinset,le_rfl,fun x h => ⟨x,by simpa using h,?_⟩⟩
  rwa [sub_self]

lemma number_pos (hx : X.Finite) (hz : 0 ∈ X) (hv : 0 ∈ V) : 0 < number X V := by
  obtain ⟨R,hr,h⟩ := optimal hx hv
  obtain ⟨u,hu,_⟩ := h _ hz
  exact (card_pos.mpr ⟨u,hu⟩).trans_le hr

lemma cost_mono (hy : Y.Finite) (hw : 0 ∈ W) (hxy : X ⊆ Y) (hwv : W ⊆ V) :
    cost X V ≤ cost Y W := by
  obtain ⟨R,hr,h⟩ := optimal hy hw
  apply Nat.log_mono_right
  refine le_trans (number_le (R := R) ?_) hr
  intro x hx
  obtain ⟨u,hu,he⟩ := h _ (hxy hx)
  exact ⟨u,hu,hwv he⟩

lemma cost_of_cover (h : HalvingCover X V J) : cost X V ≤ J := by
  obtain ⟨R,hr,h⟩ := h
  exact (Nat.log_mono_right ((number_le h).trans hr)).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

lemma cover_of_cost (hx : X.Finite) (hv : 0 ∈ V) (h : cost X V ≤ J) :
    HalvingCover X V (J+1) := by
  obtain ⟨R,hr,he⟩ := optimal hx hv
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (number X V)
  exact ⟨R,hr.trans (hh.le.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h))),he⟩

lemma cost_zero (hx : X.Finite) (hz : 0 ∈ X) (hv : SymmZero V)
    (h : cost X V ≤ 0) : X ⊆ sums 2 V := by
  obtain ⟨R,hr,he⟩ := optimal hx hv.1
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (number X V)
  rw [show Nat.log 2 (number X V) = 0 from Nat.eq_zero_of_le_zero h] at hh
  have hi : R.card ≤ 1 := by omega
  intro x hxx
  obtain ⟨u,hu,hu'⟩ := he x hxx
  obtain ⟨v,hv',hv''⟩ := he _ hz
  rw [card_le_one.mp hi v hv' u hu] at hv''
  simpa only [sub_sub_sub_cancel_right,sub_zero] using hv.sub hu' hv''

lemma cost_product (hx : X.Finite) (hy : Y.Finite) (hz : 0 ∈ X) (hz' : 0 ∈ Y)
    (hv : 0 ∈ V) (hw : 0 ∈ W) {N : ℕ} (h : number X V * number Y W ≤ N) :
    cost X V + cost Y W ≤ Nat.log 2 N := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact (Nat.mul_le_mul (Nat.pow_log_le_self _ (number_pos hx hz hv).ne')
    (Nat.pow_log_le_self _ (number_pos hy hz' hw).ne')).trans h

#print axioms cost_product
#print axioms cost_zero
end Cyclic.Orders.NearFour.Exact.Halve
end
