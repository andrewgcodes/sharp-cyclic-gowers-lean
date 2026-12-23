import OrdersMomentsSymbols
import OrdersMomentsTriple

/-! Split laws on the integral normalized tensor coefficients. Retaining
a second increment deletes every occurrence of the first from that slot. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Multi Row degree grow tail Index)
variable {k d e : ℕ} {I H : Type} [Fintype I] [AddCommGroup H]

def table (e : ℕ) (p : I → Var k → ℤ) (u : I → Row d) (α : Multi k) :=
  ∑ j, mon e (p j) α • u j

def Normal (e : ℕ) (i : Fin k) (a l r : Multi k → Row d) :=
  ∀ z : Index e i, a z.α =
    (if z.b = 0 then l z.α else 0) + r (Function.update z.α i z.b)

def Test (e : ℕ) (p : I → Var k → ℤ) (a : Params k H → I → Row d)
    (i : Fin k) (c : Params k H) (b : H) :=
  ∀ t : Fin e → Vars k,
    series (tripleForms i p) (tripleRows (a (grow i c b)) (a c) (a (tail i c b))) t = 0

lemma series_eq (p : I → Var k → ℤ) (a : I → Row d) (t : Fin e → Var k) :
    series p a t = table e p a (counts t) := by simp only [series,symbol_mon,table]

lemma Test.normal {p : I → Var k → ℤ} {a : Params k H → I → Row d}
    {i : Fin k} {c : Params k H} {b : H} (h : Test e p a i c b) :
    Normal e i (table e p (a (grow i c b))) (table e p (a c)) (table e p (a (tail i c b))) := by
  intro z
  have hh := h z.word
  rw [triple_series,sub_eq_zero] at hh
  by_cases hz : z.b = 0 <;>
    simpa only [series,Function.comp_apply,parent_symbol,first_symbol,second_symbol,
      hz,if_true,if_false,zero_smul,sum_const_zero,table] using hh

def moments (e : ℕ) (a : Params k H → Multi k → Row d) (u : Word k) (c : Params k H) :=
  if u.card ≤ e then a c (Moments.square u) else 0

lemma normal_laws {a : Params k H → Multi k → Row d} {i : Fin k} {c : Params k H} {b : H}
    (h : Normal e i (a (grow i c b)) (a c) (a (tail i c b))) (u : Word k) (hu : u.card ≤ e) :
    Moments.Equation (moments e a) i c b u := by
  have hd := (Moments.degree_square u).le.trans hu
  have he := (card_le_card (erase_subset i u)).trans hu
  have h₀ := h ⟨_,0,hd,Nat.zero_le _⟩
  have h₁ := h ⟨_,_,hd,le_rfl⟩
  simp only [Function.update_eq_self] at h₁
  simp only [if_true,Moments.erase_square] at h₀
  by_cases hi : i ∈ u
  · simp only [Moments.Equation,hi,if_true,moments,hu,he]
    rw [if_neg (by simp [Moments.square,hi]),zero_add] at h₁
    exact ⟨h₁,h₀⟩
  · simp only [Moments.Equation,hi,if_false,moments,hu,if_true]
    rw [if_pos (by simp [Moments.square,hi])] at h₁
    exact h₁

lemma normal_collapse {a : Multi k → Row d} (h : ∀ i, ∃ l r, Normal e i a l r)
    {α : Multi k} (hα : degree α ≤ e) : a α = a (Moments.square (Moments.supp α)) := by
  induction hn : degree α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    by_cases ht : ∃ i, 2 ≤ α i
    · obtain ⟨i,hi⟩ := ht
      obtain ⟨l,r,hs⟩ := h i
      have hd := Moments.degree_update α i 1
      have hx := hs ⟨α,1,hα,by omega⟩
      have hy := hs ⟨Function.update α i 1,1,by omega,by simp⟩
      simp only [one_ne_zero,if_false,zero_add,Function.update_idem] at hx hy
      rw [hx,← hy,ih _ (by omega : degree (Function.update α i 1) < n) (by omega) rfl,
        Moments.supp_update _ _ (by omega)]
    · push Not at ht
      have he : Moments.square (Moments.supp α) = α := by
        ext i
        simp [Moments.square,Moments.supp]
        have := ht i
        split <;> omega
      rw [he]

def Top (e : ℕ) (p : I → Var k → ℤ) (a : Params k H → I → Row d) :=
  moments e (fun c => table e p (a c))

variable [Fintype H]

lemma test_laws {p : I → Var k → ℤ} {a : Params k H → I → Row d} {η : ℝ}
    (h : ∀ i, pr (fun z : Params k H × H => ¬Test e p a i z.1 z.2) ≤ η) :
    Moments.Laws (Top e p a) (min e k) η := by
  intro i
  refine (pr_mono ?_).trans (h i)
  exact fun _ he ht => he fun u hu => normal_laws ht.normal u (hu.trans (min_le_left _ _))

lemma normal_prob {p : I → Var k → ℤ} {a : Params k H → I → Row d} {η : ℝ}
    (h : ∀ i, pr (fun z : Params k H × H => ¬Test e p a i z.1 z.2) ≤ η) :
    pr (fun c => ¬∀ i, ∃ l r, Normal e i (table e p (a c)) l r) ≤ k * η := by
  have ht (i : Fin k) : pr (fun c => ¬∃ l r, Normal e i (table e p (a c)) l r) ≤ η := by
    rw [← Moments.pr_grow i]
    exact (pr_mono fun _ he hg => he ⟨_,_,Test.normal hg⟩).trans (h i)
  rw [← Moments.size_index k]
  exact (pr_mono (fun _ he => not_forall.mp he)).trans (pr_union_bound ht)

end Reduce
#print axioms Reduce.normal_collapse
end Cyclic.Orders.Agreement
end
