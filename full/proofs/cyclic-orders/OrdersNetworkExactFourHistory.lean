import OrdersNetworkExactFourPosterior
import OrdersNetworkExactFourSeries

/-! The history consists of a finite mixture of current laws, always
with the same barycentre. A failed history may continue with a constant
bit. Its state is not used to advance the successful histories. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}
namespace Retain

variable [Fintype ω] [Fintype G] {μ : Law ω} {X : ω → G} {L : ℝ}
variable {I : Type} [Fintype I]

lemma next_bound (hl : 0 ≤ L) (h : Initial μ X L) (ρ : Law I) (P : I → Law ω)
    (hb : ρ.bind P = μ) (hd : ρ.avg (fun i => deficit (P i)) ≤ bank L r)
    (g : I → Tree ω (depth r) → Prop) :
    ρ.avg (fun i => (outcomes X (P i) (depth r) (g i)).avg
      (fun z => deficit (update X (P i) (depth r) (g i) z))) ≤ bank L (r+1) := by
  let k := r/16
  have he (i : I) := one_drop (P i) X h.injective k (fun w => decide (g i w))
  refine (ρ.avg_mono (fun i _ => he i)).trans ?_
  have hh := average_walk ρ P h hb k
  have hn := ρ.le_avg (a:=0) (f:=fun i => deficit (P i)) (fun _ _ => deficit_nonneg _)
  apply le_trans _ (bank_step hl hn hd)
  simp only [div_eq_mul_inv,Law.avg_add,Law.avg_const,Law.avg_mul,Law.avg_sub]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  unfold deficit
  rw [Law.avg_sub,Law.avg_const]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold k at *
  linarith only [hh]

def History (μ : Law ω) (L : ℝ) (r : ℕ) (s : Law ω → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (ρ : Law I) (P : I → Law ω), ρ.bind P = μ ∧
    ρ.avg (fun i => deficit (P i)) ≤ bank L r ∧
    ρ.avg (fun i => miss (s (P i))) ≤ spent r / 256

lemma History.start (h : Initial μ X L) {s : Law ω → Prop} (h₀ : ∀ ν, s ν) :
    History μ L 0 s := by
  refine ⟨Unit,inferInstance,Law.pure (),fun _ => μ,?_,?_,?_⟩
  · apply Law.avg_ext
    intro f
    simp
  · simpa [bank,spent,deficit] using h.high
  · simp [miss,h₀,spent]

variable {V : Type} [AddCommGroup V]
theorem History.step (hl : 0 ≤ L) (h : Initial μ X L) {s s' : Law ω → Prop}
    (ih : History μ L r s) (Y : ω → V)
    (hx : ∀ x y, walk X (depth r) x = walk X (depth r) y →
      walk Y (depth r) x = walk Y (depth r) y)
    (hs : ∀ ν, s ν → ∃ g : Tree ω (depth r) → Prop,
      (powerLaw ν (depth r)).probability (fun w => ¬g w) ≤ failure r ∧ Advances Y ν s' g) :
    History μ L (r+1) s' := by
  obtain ⟨I,hI,ρ,P,hb,hd,hm⟩ := ih
  have tests (i : I) : ∃ g : Tree ω (depth r) → Prop,
      (powerLaw (P i) (depth r)).probability (fun w => ¬g w) ≤ failure r ∧
      (s (P i) → Advances Y (P i) s' g) := by
    by_cases hq : s (P i)
    · obtain ⟨g,hg,ht⟩ := hs (P i) hq
      exact ⟨g,hg,fun _ => ht⟩
    refine ⟨fun _ => True,?_,fun h => (hq h).elim⟩
    simp only [Law.probability,not_true_eq_false,if_false,Law.avg_const]
    unfold failure
    positivity
  choose g hg ha using tests
  let Q := fun i => outcomes X (P i) (depth r) (g i)
  let R := fun i => update X (P i) (depth r) (g i)
  refine ⟨I × (G × Bool),inferInstance,ρ.extend Q,fun z => R z.1 z.2,?_,?_,?_⟩
  · apply Law.avg_ext
    intro f
    rw [Law.avg_bind,Law.avg_extend,← hb,Law.avg_bind]
    apply Law.avg_congr
    intro i _
    have hu : (Q i).bind (R i) = P i := barycentre X (P i) _ (g i)
    exact (Law.avg_bind _ _ f).symm.trans (congrArg (fun ν : Law ω => ν.avg f) hu)
  · rw [Law.avg_extend]
    exact next_bound hl h ρ P hb hd g
  · rw [Law.avg_extend]
    have ht (i) := failure_le X Y (P i) s' (g i) hx _ (ha i) (hg i)
    apply (ρ.avg_mono (fun i _ => ht i)).trans
    rw [Law.avg_add,Law.avg_const,spent_step,add_div]
    exact add_le_add hm (failure_rate r)

#print axioms next_bound
#print axioms History.step
end Retain
end Cyclic.Orders.NearFour.Exact
end
