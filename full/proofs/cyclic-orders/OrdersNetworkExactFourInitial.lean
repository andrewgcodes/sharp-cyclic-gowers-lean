import OrdersNetworkExactFourWalk
import OrdersPromoteNearFourRecordTrim
import ShortIndividualMetric

/-! The minimizing law is chosen once on the original label set.
Its entropy bounds use only the size of the actual difference set. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}
namespace Retain

variable [Fintype ω] [Fintype G] {L : ℝ}

structure Initial (μ : Law ω) (X : ω → G) (L : ℝ) : Prop where
  injective : Function.Injective X
  high : Real.log (Fintype.card ω) - μ.H ≤ 1000*L
  slow : ∀ k, (full μ X k).H ≤ μ.H + (51/50)^k*(200*L)

lemma initial [Nonempty ω] {α : Type} [Fintype α] [Nonempty α] (X : ω → G)
    (hi : Function.Injective X) (φ : ω × ω → α) (hφ : determines φ (diff X X))
    (hc : Fintype.card α ≤ 2^n * Fintype.card ω) :
    ∃ μ, Initial μ X n := by
  let B := Short.Individual.exactBalls G
  let π := AddMonoidHom.id G
  have hr : B.reads π := fun h => h
  have hp : B.precise X φ 1 := fun i j e => sub_eq_zero.mpr (hφ i j e)
  obtain ⟨μ,ν,h⟩ := ideal_exists φ
  have h₀ := B.loss_nonneg μ ν X φ π hr hi hp
  obtain ⟨hd,hh⟩ := base_bounds μ ν φ h h₀ n (Metric.Record.card_ratio α ω hc)
  refine ⟨μ,hi,hh,?_⟩
  intro m
  have hm : (full μ X m).H ≤ B.value μ X m (expansion^m) :=
    B.rate_hi _ (walk X m) _ π hr
  apply (hm.trans (B.slow_record μ ν X φ π hr hi hp h m)).trans
  gcongr

#print axioms initial
end Retain
end Cyclic.Orders.NearFour.Exact
end
