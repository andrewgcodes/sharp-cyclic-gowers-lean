import OrdersWalkBoundPack

/-! One law supplies both the translation estimates and
the packing bound. All constants are independent of the vertical
error group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



open NearFour.Metric.Record (value_margin popular card_ratio)
variable {I V H α : Type} [Fintype I] [Nonempty I] [AddCommGroup V] [AddCommGroup H]
    [Fintype H] [Fintype α] {B : Balls V} {π : V →+ H} {X : I → V}

lemma log_bound (hI : Fintype.card I ≤ 2^(l+1)) (μ : Law I) : μ.H ≤ (l:ℝ)+1 := by
  apply μ.H_card.trans
  have hh : (Fintype.card I:ℝ) ≤ (2:ℝ)^(l+1) := by exact_mod_cast hI
  apply (Real.log_le_log (by positivity) hh).trans
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
  exact mul_le_of_le_one_right (by positivity) NearFour.Metric.Record.log2_hi

set_option maxHeartbeats 1700000 in
theorem record (φ : I × I → α) (hπ : B.reads π) (hi : Function.Injective (π ∘ X))
    (hφ : B.precise X φ 1)
    (hα : Fintype.card α ≤ 2^n*Fintype.card I) (hI : Fintype.card I ≤ 2^(l+1))
    (hn : 1 ≤ n) (hl : l ≤ n^2) (hx : mulBase 1*n ≤ (2^u)^2) (hj : j+1=16*u) :
    ∃ (S : I → Prop) (T : Finset V), eps (10001*n) ≤ pr S ∧ T.card < width u ∧
      let t := expansion^(16*u)
      ∀ a b, S a → S b → B.spans T (width u*t+width u*t+t) (X a-X b) := by
  have : Nonempty α := ⟨φ (Classical.arbitrary _)⟩
  obtain ⟨μ,ν,h⟩ := ideal_exists φ
  have h₀ := B.loss_nonneg μ ν X φ π hπ hi hφ
  obtain ⟨hd,hh⟩ := base_bounds μ ν φ h h₀ (n:ℝ) (card_ratio α I hα)
  have hv := value_margin (A:=1) hπ hi hφ h (by simpa only [one_mul] using hn)
    (by simpa only [one_mul] using hd) hx hj.le
  have hw := minimum hn hx
  obtain ⟨S,hS,hm⟩ := B.near_periods π hπ μ X hi j _ _ (penalty_pos u)
    (hv.trans_le (add_le_add le_rfl (moves_margin hj hw)))
  obtain ⟨T,hT,hspan⟩ := compress hw (hv.trans_le
    ((add_le_add (log_bound hI μ) le_rfl).trans (entropy_small hn hl hx))) hm
  rw [hj] at hspan
  exact ⟨S,T,popular μ hn hh le_rfl hS,hT,hspan⟩

#print axioms record
end Cyclic.Orders.Joint.Walks
end
