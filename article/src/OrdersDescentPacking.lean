import OrdersDefs
import Mathlib.Analysis.SpecificLimits.Normed

/-! Packing separated words by the two exponential moments of Hamming distance. -/

noncomputable section
namespace Cyclic.Orders.Packing
open Finset Filter
open scoped Classical BigOperators symmDiff
set_option autoImplicit false

variable {d m k n : ℕ}

theorem moment (d : ℕ) : ∑ s : Word d, 2 ^ s.card = (3 : ℕ)^d := by
  simpa [powerset_univ] using
    (prod_one_add (f := fun _ : Fin d => (2 : ℕ)) univ).symm

def cost (w v : Word d) := 2 ^ (w ∆ v).card + 2 ^ (w ∆ v)ᶜ.card

theorem total_cost (w : Word d) : (∑ v, cost w v) = 2 * 3 ^ d := by
  let e : Equiv.Perm (Word d) :=
    Function.Involutive.toPerm _ (symmDiff_symmDiff_cancel_left w)
  let g : Equiv.Perm (Word d) := Function.Involutive.toPerm (·ᶜ) compl_compl
  let f : Word d → ℕ := fun s => 2 ^ s.card
  unfold cost
  rw [sum_add_distrib]
  change (∑ v, f (e v)) + (∑ v, f ((e.trans g) v)) = _
  rw [Equiv.sum_comp e f, Equiv.sum_comp (e.trans g) f, two_mul]
  exact congrArg₂ (· + ·) (moment d) (moment d)

theorem cheap {w v : Word (3*n)} (h : cost w v < 2 ^ (2*n)) : apart w v := by
  have h₁ : (w ∆ v).card < 2*n := by
    by_contra! hn
    have hm := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
    exact (not_le.mpr h) (hm.trans (Nat.le_add_right _ _))
  have h₂ : (w ∆ v)ᶜ.card < 2*n := by
    by_contra! hn
    have hm := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
    exact (not_le.mpr h) (hm.trans (Nat.le_add_left _ _))
  rw [Finset.card_compl, Fintype.card_fin] at h₂
  unfold apart
  rw [← Finset.symmDiff_def]
  omega

theorem extend (w : Fin m → Word (3*n)) (hm : m * (2 * 3 ^ (3*n)) < 32 ^ n) :
    ∃ v, ∀ i, apart (w i) v := by
  have hb : ∃ v, (∑ i, cost (w i) v) < 2 ^ (2*n) := by
    by_contra! h
    have hh : (∑ _ : Word (3*n), (2:ℕ) ^ (2*n)) ≤ ∑ v, ∑ i, cost (w i) v :=
      sum_le_sum fun v _ => h v
    rw [sum_comm (f := fun v i => cost (w i) v)] at hh
    simp only [total_cost, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Word,
      Fintype.card_finset] at hh
    rw [← pow_add, ← Nat.add_mul, pow_mul] at hh
    exact (not_le.mpr hm) hh
  obtain ⟨v, hv⟩ := hb
  refine ⟨v, fun i => cheap ?_⟩
  exact lt_of_le_of_lt (single_le_sum (f := fun i => cost (w i) v) (fun _ _ => Nat.zero_le _) (mem_univ i)) hv

theorem pack (hm : m * (2 * 3 ^ (3*n)) < 32 ^ n) :
    ∃ w : Fin (m+1) → Word (3*n), spread w := by
  induction m with
  | zero =>
    refine ⟨fun _ => ∅, fun i j hij => False.elim (hij ?_)⟩
    omega
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ m)) hm)
    obtain ⟨v, hv⟩ := extend w hm
    refine ⟨Fin.cons v w, ?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
      unfold apart; rw [union_comm]; exact hv _
    · intro _; simp only [Fin.cons_zero, Fin.cons_succ]; exact hv _
    · intro h; simp only [Fin.cons_succ]; exact hw _ _ (fun he => h (congrArg Fin.succ he))


/-- Number of Boolean monomials needed to span all the labels of degree below `k`. -/
def monomials (d k : ℕ) : Finset (Word d) := univ.filter (fun s => s.card < k)

theorem monomials_card (hd : 0 < d) :
    (monomials d k).card ≤ k * d^k := by
  have hsub : monomials d k ⊆
      (range k).biUnion (fun j => (univ : Word d).powersetCard j) := by
    intro s hs
    exact mem_biUnion.mpr ⟨s.card, mem_range.mpr (mem_filter.mp hs).2,
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _j ∈ range k, d^k := by
      refine sum_le_sum fun j hj => ?_
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hd (mem_range.mp hj).le)
    _ = k * d^k := by rw [sum_const, card_range, smul_eq_mul]

/-- The exponential saving in the packing bound absorbs any fixed degree. -/
theorem room (k : ℕ) :
    ∃ n : ℕ, 6*k+10 ≤ 3*n+1 ∧ (monomials (3*n) k).card * (2 * 3^(3*n)) < 32^n := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (by norm_num : (0 : ℝ) ≤ 27/32) (by norm_num)).const_mul ((k : ℝ) * 3^k * 2)
  rw [mul_zero] at ht
  obtain ⟨n, hn, hh⟩ := ((eventually_ge_atTop (6*k+10)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  refine ⟨n, by omega, lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (monomials_card (by omega : 0 < 3*n))) ?_⟩
  have hw : ((k : ℝ) * 3^k * 2) * ((n : ℝ) ^ k * ((27 : ℝ)/32) ^ n) < 1 := hh
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity)] at hw
  rw [pow_mul, mul_pow, show (3 : ℕ)^3 = 27 by norm_num]
  have hg : ((k : ℝ) * (3^k * (n:ℝ)^k)) * (2 * 27^n) < 32^n := by
    calc
      _ = ((k:ℝ) * 3^k * 2) * ((n:ℝ)^k * 27^n) := by ring
      _ < _ := hw
  exact_mod_cast hg

#print axioms pack
#print axioms room

end Cyclic.Orders.Packing
end
