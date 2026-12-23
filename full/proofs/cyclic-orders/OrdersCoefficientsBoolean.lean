import OrdersGowersBoolean

/-! The minimum support bound for a Boolean polynomial with values in
an arbitrary abelian group. In particular the codomain can have torsion. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Completion
open scoped Classical BigOperators
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] {k d : ℕ}

def edge (i : Fin d) (f : Word d → V) (w : Word d) :=
  f (w.erase i) - f (insert i w)

lemma low_edge {f : Word d → V} (hf : low (k+1) f) (i : Fin d) :
    low k (edge i f) := by
  rw [low_iff] at hf ⊢
  intro s hs
  by_cases hi : i ∈ s
  · have h : (fun t => edge i f (insert i t)) = edge i f := by
      funext t
      simp [edge]
    have hv := variation_insert (edge i f) (notMem_erase i s)
    rw [insert_erase hi,h,sub_self] at hv
    exact hv
  · have hv := hf (insert i s) (by rw [card_insert_of_notMem hi]; omega)
    rw [variation_insert _ hi,← variation_sub] at hv
    exact (variation_congr (fun t ht => by
      change f (t.erase i) - f (insert i t) = _
      rw [erase_eq_of_notMem (show i ∉ t from fun h => hi (ht h))])).trans hv

lemma const_or_edge (f : Word d → V) :
    (∀ s, f s = f ∅) ∨ ∃ i s, edge i f s ≠ 0 := by
  by_cases h : ∃ i s, edge i f s ≠ 0
  · exact Or.inr h
  push Not at h
  left
  intro s
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    have he := h i s
    rw [edge,erase_eq_of_notMem hi,sub_eq_zero] at he
    exact he.symm.trans ih

def toggle (i : Fin d) (w : Word d) :=
  if i ∈ w then w.erase i else insert i w

lemma toggle_inv (i : Fin d) : Function.Involutive (toggle i) := by
  intro w
  by_cases hi : i ∈ w
  · simp [toggle,hi,insert_erase hi]
  · simp [toggle,hi,erase_insert hi]

lemma edge_support (f : Word d → V) (i : Fin d) :
    Cube.pr (fun w => edge i f w ≠ 0) ≤ 2 * Cube.pr (fun w => f w ≠ 0) := by
  have h := Cube.pr_equiv (toggle_inv i).toPerm (fun w => f w ≠ 0)
  rw [two_mul]
  suffices Cube.pr (fun w => edge i f w ≠ 0) ≤
      Cube.pr (fun w => f w ≠ 0) + Cube.pr (fun w => f (toggle i w) ≠ 0) by
    exact this.trans_eq (congrArg (fun a => Cube.pr (fun w => f w ≠ 0) + a) h)
  unfold Cube.pr Law.probability
  rw [← Law.avg_add]
  apply Law.avg_mono
  intro w _
  have he : edge i f w ≠ 0 → f w ≠ 0 ∨ f (toggle i w) ≠ 0 := by
    intro hne
    by_contra! hz
    apply hne
    by_cases hi : i ∈ w
    · simpa only [toggle,hi,if_true,edge,insert_eq_of_mem hi,hz.1,sub_zero] using hz.2
    · simp only [toggle,hi,if_false] at hz
      rw [edge,erase_eq_of_notMem hi,hz.1,hz.2,sub_zero]
  split_ifs <;> norm_num
  tauto

theorem boolean_support {f : Word d → V} (hf : low (k+1) f) (hne : ∃ w, f w ≠ 0) :
    eps k ≤ Cube.pr (fun w => f w ≠ 0) := by
  induction k generalizing f with
  | zero =>
    have hconst (w : Word d) : f w = f ∅ := by
      obtain ⟨c,hc,he⟩ := hf
      rw [he,he]
      simp only [powerset_empty,sum_singleton]
      refine sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)) ?_
      exact fun s _ hs => hc s (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
    obtain ⟨w,hw⟩ := hne
    rw [hconst] at hw
    rw [show eps 0 = 1 by simp [eps],← Cube.pr_true (Word d)]
    exact Cube.pr_mono fun s _ => (hconst s).symm ▸ hw
  | succ k ih =>
    rcases const_or_edge f with h|⟨i,s,hs⟩
    · obtain ⟨w,hw⟩ := hne
      rw [h w] at hw
      have h1 : eps (k+1) ≤ 1 := by
        rw [eps]
        exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
      rw [← Cube.pr_true (Word d)] at h1
      exact h1.trans (Cube.pr_mono fun s _ => (h s).symm ▸ hw)
    · have hb := (ih (low_edge hf i) ⟨s,hs⟩).trans (edge_support f i)
      rw [show eps (k+1) = eps k / 2 by simp only [eps,pow_succ,div_mul_eq_div_div]]
      linarith only [hb]

#print axioms boolean_support
end Cyclic.Orders.Coefficients
end
