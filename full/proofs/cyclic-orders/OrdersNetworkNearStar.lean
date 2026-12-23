import OrdersNearDefs
import OrdersDescentChord

/-! The star at any vertex determines the base and all the steps.
Summing the star entropy bounds counts every vertex exactly d+1 times.
No invertibility assumption on the group is needed. -/

noncomputable section
namespace Cyclic.Orders.Near
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {H : Type} [AddCommGroup H]

namespace Basis

lemma subadditive {Ω I : Type} [Fintype Ω] (μ : Law Ω) {B : Type} [Fintype B]
    (X : I → Ω → B) (s : Finset I) {A : Type} [Fintype A] (Y : Ω → A)
    (h : ∀ x y, Y x = Y y → (∀ i ∈ s, X i x = X i y) → x = y) :
    μ.H ≤ μ.ent Y + ∑ i ∈ s, μ.ent (X i) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have hi : Function.Injective Y := fun _ _ e => h _ _ e (by simp)
    rw [sum_empty,add_zero,Law.ent,μ.H_map_inj _ hi]
  | @insert i s hi ih =>
    have hs := ih (Y ⊗ᵥ X i) (by
      intro x y he hx
      obtain ⟨hy,hj⟩ := (pair_eq_iff _ _ _ _).mp he
      exact h x y hy (by simpa only [forall_mem_insert] using And.intro hj hx))
    rw [sum_insert hi,← add_assoc]
    exact hs.trans (add_le_add (μ.subadd _ _) le_rfl)

def turn (i : Fin d) (w : Word d) := if i ∈ w then w.erase i else insert i w

lemma twice (i : Fin d) (w : Word d) : turn i (turn i w) = w := by
  by_cases h : i ∈ w
  · simp [turn,h,insert_erase h]
  simp [turn,h]

def perm (i : Fin d) : Equiv.Perm (Word d) := ⟨turn i,turn i,twice i,twice i⟩

lemma slot_change (w : Word d) (i : Fin d) (x : Params d H) :
    slot (turn i w) x = slot w x + if i ∈ w then -x.1 i else x.1 i := by
  unfold slot Gowers.vertex turn
  by_cases h : i ∈ w
  · rw [if_pos h,if_pos h,← sum_erase_add w x.1 h]
    abel
  rw [if_neg h,if_neg h,sum_insert h]
  abel

lemma recover (w : Word d) (x y : Params d H)
    (hw : slot w x = slot w y) (h : ∀ i : Fin d, slot (turn i w) x = slot (turn i w) y) :
    x = y := by
  have he : x.1 = y.1 := by
    funext i
    have hi := h i
    rw [slot_change,slot_change,hw,add_right_inj] at hi
    by_cases hc : i ∈ w <;> simpa [hc] using hi
  rw [slot,slot,Gowers.vertex,Gowers.vertex,he,add_left_inj] at hw
  exact Prod.ext he hw

variable [Fintype H]
variable (μ : Law (Params d H))

theorem star_entropy (w : Word d) :
    μ.H ≤ μ.ent (slot w) + ∑ i : Fin d, μ.ent (slot (turn i w)) :=
  subadditive μ (fun i => slot (turn i w)) univ (slot w)
    (fun x y he h => recover w x y he (fun i => h i (mem_univ i)))

lemma log_card (d : ℕ) (H : Type) [Fintype H] :
    Real.log (Fintype.card (Params d H)) =
      ((d:ℝ)+1) * Real.log (Fintype.card H) := by
  unfold Params
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ← pow_succ,Nat.cast_pow,Real.log_pow,Nat.cast_add_one]

def deficit (w : Word d) := divAt μ (Law.unif _) (slot w)

lemma deficit_eq (w : Word d) :
    deficit μ w = Real.log (Fintype.card H) - μ.ent (slot w) := by
  rw [deficit,divAt,slot_uniform,Law.KL_unif]
  rfl

theorem star_cost (w : Word d) :
    deficit μ w + ∑ i : Fin d, deficit μ (turn i w) ≤ μ.KL (Law.unif _) := by
  simp only [deficit_eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Law.KL_unif,log_card]
  linarith only [star_entropy μ w]

theorem all_cost : ((d:ℝ)+1) * (∑ w, deficit μ w) ≤
    (Fintype.card (Word d):ℝ) * μ.KL (Law.unif _) := by
  have h := sum_le_sum (s := univ) fun w _ => star_cost μ w
  have he (i : Fin d) : ∑ w, deficit μ (turn i w) = ∑ w, deficit μ w :=
    Equiv.sum_comp (perm i) (deficit μ)
  rw [sum_add_distrib,sum_comm (f := fun w i => deficit μ (turn i w))] at h
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith only [h]

#print axioms recover
#print axioms star_cost
#print axioms all_cost
end Basis
end Cyclic.Orders.Near
end
