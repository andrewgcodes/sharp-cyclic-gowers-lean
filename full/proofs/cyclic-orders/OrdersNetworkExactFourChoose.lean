import OrdersNetworkExactFourHistory

/-! At least three quarters of the history mass succeeds. Selecting a
successful posterior with bounded deficit retains many distinct labels. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}
namespace Retain

variable [Fintype ω] [Fintype G] {μ : Law ω} {X : ω → G} {L : ℝ}

lemma History.choose {s : Law ω → Prop} (h : History μ L N s)
    (hl : 0 < L) (hn : (N:ℝ) ≤ L) :
    ∃ ν, s ν ∧ deficit ν ≤ 2 * (constant * L) := by
  obtain ⟨I,hI,ρ,P,_,hd,hf⟩ := h
  let M := constant * L
  have hp : 0 < M := by unfold M constant; positivity
  have hd' : ρ.avg (fun i => deficit (P i)) ≤ M := hd.trans (bank_le hn)
  have hf' : ρ.avg (fun i => miss (s (P i))) ≤ 1/4 := by
    apply hf.trans
    linarith only [spent_bound N]
  let F := fun i => deficit (P i) + (2*M) * miss (s (P i))
  have ht : ρ.avg F < 2*M := by
    unfold F
    rw [Law.avg_add,Law.avg_smul]
    linarith only [hd',hp,mul_le_mul_of_nonneg_left hf' (by positivity : 0 ≤ 2*M)]
  obtain ⟨i,_,hi⟩ := ρ.low_value _ _ ht
  unfold F miss at hi
  by_cases hs : s (P i)
  · rw [if_pos hs,mul_zero,add_zero] at hi
    exact ⟨P i,hs,hi.le⟩
  rw [if_neg hs,mul_one] at hi
  exact False.elim (hi.not_ge (le_add_of_nonneg_left (deficit_nonneg _)))

theorem iterate {V : Type} [AddCommGroup V] (Y : ω → V)
    (h : Initial μ X L) (hl : 0 < L) (hn : (N:ℝ) ≤ L)
    (hx : ∀ k ≤ N, ∀ x y, walk X k x = walk X k y → walk Y k x = walk Y k y)
    (state : ℕ → Law ω → Prop) (h₀ : ∀ ν, state 0 ν)
    (hs : ∀ i < N, ∀ ν, state i ν →
      ∃ g : Tree ω (depth i) → Prop,
        (powerLaw ν (depth i)).probability (fun w => ¬g w) ≤ failure i ∧
        Advances Y ν (state (i+1)) g) :
    ∃ ν, state N ν ∧ deficit ν ≤ 2 * (constant * L) := by
  have hist (i : ℕ) (hi : i ≤ N) : History μ L i (state i) := by
    induction i with
    | zero => exact History.start h h₀
    | succ i ih =>
      exact History.step hl.le h (ih (by omega)) Y
        (hx _ (by unfold depth;omega)) (hs i hi)
  exact (hist N le_rfl).choose hl hn

lemma many (ν : Law ω) (h : 2 * deficit ν ≤ n) :
    Fintype.card ω ≤ 2^n*(univ.filter (fun i => 0 < ν.mass i)).card := by
  have : Nonempty ω := ν.type_nonempty
  let P := fun i => 0 < ν.mass i
  let ρ := Law.unif ω
  have ht := ν.KL_support ρ (fun i _ => Law.unif_positive i) P (fun _ h => h)
  have hp : 0 < ρ.probability P := by
    obtain ⟨i,hi,_⟩ := ν.low_value (fun _ => 0) 1 (by simp)
    exact ρ.prob_pos _ (Law.unif_positive i) hi
  have he : (-Real.log (ρ.probability P)) ≤ deficit ν :=
    ht.trans_eq (Law.KL_unif ν)
  have ha := (Real.exp_le_exp.mpr he).trans (Metric.Record.exp_dyadic h)
  rw [Real.exp_neg,Real.exp_log hp,inv_eq_one_div,div_le_iff₀ hp,show ρ = Law.unif ω from rfl,
    Law.unif_prob,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at ha
  exact_mod_cast ha

#print axioms iterate
#print axioms many
end Retain
end Cyclic.Orders.NearFour.Exact
end
