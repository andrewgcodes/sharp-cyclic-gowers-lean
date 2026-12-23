import OrdersMomentsCoeff

/-! The second increment detects every coefficient with positive exponent.
Reading it once removes *all* the excess exponent at that axis. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k e : ℕ} {A H J : Type} [AddCommGroup A] [AddCommGroup H]

def supp (α : Multi k) : Word k := univ.filter fun i => 0 < α i

def square (u : Word k) : Multi k := fun i => if i ∈ u then 1 else 0

def supportCoeff (e : ℕ) (a : Multi k → A) (u : Word k) :=
  if u.card ≤ e then normCoeff e a (square u) else 0

def Admits (e : ℕ) (a : Multi k → A) := ∀ i, ∃ l r, splitCoeff e i a l r

lemma degree_square (u : Word k) : degree (square u) = u.card := by
  simp [degree,square]

lemma supp_card (α : Multi k) : (supp α).card ≤ degree α := by
  rw [← degree_square]
  apply sum_le_sum
  intro i _
  by_cases h : 0 < α i
  · simpa [square,supp,h] using (show 1 ≤ α i from h)
  · simp [square,supp,h]

lemma erase_square (u : Word k) (i : Fin k) :
    Function.update (square u) i 0 = square (u.erase i) := by
  ext j
  by_cases hj : j = i <;> simp [square,hj]

lemma supp_update (α : Multi k) (i : Fin k) (hi : 0 < α i) :
    supp (Function.update α i 1) = supp α := by
  ext j
  by_cases hj : j = i <;> simp [supp,hj,hi]

lemma collapse_step {a l r : Multi k → A} {i : Fin k} (hs : splitCoeff e i a l r)
    {α : Multi k} (h : degree α ≤ e) (hi : 0 < α i) :
    normCoeff e a α = normCoeff e a (Function.update α i 1) := by
  have hd := degree_update α i 1
  have h' : degree (Function.update α i 1) ≤ e := by omega
  have hi' : 1 ≤ Function.update α i 1 i := by simp
  rw [normalize_split hs h (show 1 ≤ α i from hi),normalize_split hs h' hi',
    Function.update_idem]
  simp

theorem collapse {a : Multi k → A} (ha : Admits e a) {α : Multi k} (h : degree α ≤ e) :
    normCoeff e a α = supportCoeff e a (supp α) := by
  induction hn : degree α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    by_cases hlarge : ∃ i, 2 ≤ α i
    · obtain ⟨i,hi⟩ := hlarge
      obtain ⟨l,r,hs⟩ := ha i
      have hd := degree_update α i 1
      rw [collapse_step hs h (by omega),ih _ (by omega : degree (Function.update α i 1) < n)
        (by omega) rfl,supp_update _ _ (by omega)]
    · push Not at hlarge
      have he : square (supp α) = α := by
        ext i
        simp [square,supp]
        have := hlarge i
        split <;> omega
      rw [supportCoeff,if_pos ((supp_card _).trans h),he]

def supportTable (e : ℕ) (a : Params k H → Multi k → A) (u : Word k) (c : Params k H) :=
  supportCoeff e (a c) u

lemma support_equations {a : Params k H → Multi k → A} {i : Fin k}
    {c : Params k H} {b : H} (hs : splitCoeff e i (a (grow i c b)) (a c) (a (tail i c b)))
    (u : Word k) (hu : u.card ≤ e) : Equation (supportTable e a) i c b u := by
  have hd : degree (square u) ≤ e := (degree_square u).le.trans hu
  have h₀ := normalize_split hs hd (Nat.zero_le _)
  have h₁ := normalize_split hs hd (le_refl (square u i))
  rw [Function.update_eq_self] at h₁
  rw [if_pos rfl] at h₀
  have he : (u.erase i).card ≤ e := (card_le_card (erase_subset _ _)).trans hu
  by_cases hi : i ∈ u
  · simp only [Equation,hi,if_true,supportTable,supportCoeff,hu,he]
    rw [if_neg (by simp [square,hi]),zero_add] at h₁
    rw [erase_square] at h₀
    exact ⟨h₁,h₀⟩
  · simp only [Equation,hi,if_false,supportTable,supportCoeff,hu,if_true]
    rw [if_pos (by simp [square,hi])] at h₁
    exact h₁

def Formal [Fintype H] (e : ℕ) (a : Params k H → Multi k → A) (η : ℝ) :=
  ∀ i, pr (fun z : Params k H × H =>
    ¬splitCoeff e i (a (grow i z.1 z.2)) (a z.1) (a (tail i z.1 z.2))) ≤ η

theorem formal_laws [Fintype H] {a : Params k H → Multi k → A} {η : ℝ}
    (ha : Formal e a η) : Laws (supportTable e a) (min e k) η := by
  intro i
  refine (pr_mono ?_).trans (ha i)
  exact fun _ he h => he fun u hu => support_equations h u (hu.trans (min_le_left _ _))

lemma admits_prob [Fintype H] {a : Params k H → Multi k → A} {η : ℝ} (ha : Formal e a η) :
    pr (fun c => ¬Admits e (a c)) ≤ k * η := by
  have hi (i : Fin k) : pr (fun c => ¬∃ l r, splitCoeff e i (a c) l r) ≤ η := by
    rw [← pr_grow i]
    exact (pr_mono fun _ h he => h ⟨_,_,he⟩).trans (ha i)
  rw [← size_index k]
  exact (pr_mono (fun c h => not_forall.mp h)).trans (pr_union_bound hi)

#print axioms collapse
#print axioms formal_laws
end Cyclic.Orders.Moments
end
