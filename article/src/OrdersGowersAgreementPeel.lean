import OrdersGowersAgreementDefs
import OrdersGowersCompletion

/-! Peel off exact derivative models by ambient mass. Only bases are
removed from the event. Reflection restores the internal cube hypothesis
on the remaining bases for each application of the induction hypothesis. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Start
open Finset Cube Sharp
open scoped Classical BigOperators
set_option autoImplicit false
variable {d j m b n a : ℕ} {H : Type} [AddCommGroup H] [Fintype H]

def covered (q : H → ℝ) (S : Finset (H → ℝ)) (x : H) :=
  ∃ f ∈ S, q x = f x

theorem peel (q : H → ℝ) {δ τ : ℝ} (hδ : 0 < δ)
    (h : ∀ R : H → Prop, δ^(2^d) ≤ pr (exactCube (d := d) R q) →
      ∃ (A : H → Prop) (f : H → ℝ), (∀ x, A x → R x) ∧ τ ≤ pr A ∧
        NP j b f ∧ ∀ x, A x → q x = f x)
    (l : ℕ) (R : H → Prop) (hl : pr R ≤ l*τ) :
    ∃ S : Finset (H → ℝ), S.card ≤ l ∧ (∀ f ∈ S, NP j b f) ∧
      pr (fun z : Params d H => exactCube (fun _ => True) q z ∧ R z.2 ∧
        ¬ covered q S z.2) ≤ δ := by
  induction l generalizing R with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hl
    refine ⟨∅,le_rfl,by simp,?_⟩
    have he (x) : ¬R x := fun hx => (not_lt_of_ge hl)
      (Law.prob_pos _ R (Law.unif_positive x) hx)
    simp only [he,and_false,false_and]
    simpa [pr_num,Counting.num_sum] using hδ.le
  | succ l ih =>
    by_cases hr : δ ≤ pr (fun z : Params d H => exactCube (fun _ => True) q z ∧ R z.2)
    · obtain ⟨A,f,ha,hp,hf,he⟩ := h R ((pow_le_pow_left₀ hδ.le hr _).trans
        (base_to_all (fun _ => True) R q (fun _ _ => trivial)))
      rw [split_pr R A ha,Nat.cast_succ,add_mul,one_mul] at hl
      obtain ⟨S,hs,Hs,hS⟩ := ih (fun x => R x ∧ ¬A x) (by linarith)
      refine ⟨insert f S,(card_insert_le _ _).trans (Nat.succ_le_succ hs),?_,?_⟩
      · intro g hg
        rcases mem_insert.mp hg with rfl | hg
        · exact hf
        exact Hs g hg
      apply le_trans _ hS
      refine pr_mono fun z hz => ⟨hz.1,⟨hz.2.1,fun hu =>
        hz.2.2 ⟨f,mem_insert_self ..,he _ hu⟩⟩,?_⟩
      rintro ⟨g,hg,hg'⟩
      exact hz.2.2 ⟨g,mem_insert_of_mem hg,hg'⟩
    exact ⟨∅,by simp,by simp,(pr_mono fun _ hz => ⟨hz.1,hz.2.1⟩).trans (le_of_not_ge hr)⟩

/-- The scale n+1 leaves at least half the initial mass after pruning. -/
theorem lists (ih : SparseReal d a b) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → ∀ q : Domain p a b → ℝ,
      ∃ S : Finset (Domain p a b → ℝ), S.card ≤ 2^(c*((n+1)*2^d)) ∧
        (∀ f ∈ S, NP (d-1) (((n+1)*2^d)^c) f) ∧
        pr (fun z : Params d (Domain p a b) =>
          exactCube (fun _ => True) q z ∧ ¬covered q S z.2) ≤ eps (n+1) := by
  obtain ⟨c,hc,Hc⟩ := ih
  refine ⟨c,hc,fun n hn => ?_⟩
  let m := (n+1)*2^d
  obtain ⟨P,hP⟩ := Hc m (by
    unfold m
    exact (show 2 ≤ n+1 by omega).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  refine ⟨P,?_⟩
  intro p _ hp q
  have hsize : pr (fun _ : Domain p a b => True) ≤ ((2^(c*m):ℕ):ℝ)*eps (c*m) := by
    rw [eps,Nat.cast_pow,Nat.cast_ofNat,mul_one_div,div_self (by positivity)]
    exact (pr_range _).2
  obtain ⟨S,hs,hf,he⟩ := peel (d := d) (j := d-1) (b := m^c) q (eps_pos (n+1))
    (fun R hr => hP hp R q (by rw [eps_pow]; exact hr)) _ _ hsize
  exact ⟨S,hs,hf,by simpa only [true_and] using he⟩

#print axioms peel
#print axioms lists
end Cyclic.Orders.Agreement.Start
end
