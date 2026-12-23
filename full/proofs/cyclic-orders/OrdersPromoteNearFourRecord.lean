import OrdersPromoteNearFourRecordPacking
import OrdersPromoteNearFourRecordGrowth

/-! Translation and packing records of the same law. The shorter walk
and the number of independent blocks are both comparable to n⁴, so
the longer walk has order n⁸ leaves and needs O(n^(3/2)) extra bits. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Balls
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
namespace Record

theorem witness {A n : ℕ} (ha : 1 ≤ A) (hn : 2 ≤ n)
    {I H V α : Type} [Fintype I] [Nonempty I] [AddCommGroup H] [Fintype H]
    [AddCommGroup V] [Fintype α] (B : Balls V) (π : V →+ H) (hπ : B.reads π)
    (X : I → V) (hi : Function.Injective (π ∘ X))
    (φ : I × I → α) (hφ : B.precise X φ 1)
    (hα : Fintype.card α ≤ 2^(A*n)*Fintype.card I)
    (hH : Fintype.card H ≤ 2^(A*n)*Fintype.card I) :
    ∃ (μ : Law I) (S R : I → Prop) (j l t J : ℕ),
      Real.log (Fintype.card H) - μ.H ≤ 1001*((A*n:ℕ):ℝ) ∧
      j+1 = l ∧ (mulBase A*n)^4 ≤ 2^l ∧ 2^l ≤ (4*(mulBase A*n))^4 ∧
      eps (budget A*n) ≤ Cube.pr S ∧
      (∀ a b, S a → S b → B.moves (powerLaw μ (j+1)) (walk X (j+1))
        (X a-X b) t (1/1000000)) ∧
      3/4 ≤ μ.probability R ∧
      (∀ i, R i → μ.mass i ≤ (2:ℝ)^(budget A*n)/Fintype.card H) ∧
      t ≤ 2^(budget A*n) ∧ J^2 ≤ budget A*n^3 ∧ J+budget A*n+10 ≤ 2^l ∧
      ∃ (D : Tree I (j+1+l) → Prop) (Y : Type) (_ : Fintype Y) (f : Tree I (j+1+l) → Y),
        1/2 ≤ (powerLaw μ (j+1+l)).probability D ∧ Fintype.card Y ≤ Fintype.card H*2^J ∧
          ∀ a b, D a → D b → f a = f b → B.near t (walk X (j+1+l) a - walk X (j+1+l) b) := by
  have hL : 1 ≤ A*n := Nat.mul_pos ha (by omega)
  have hC : 10001*(A*n) ≤ budget A*n := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (budget_large ha).1
  have hQ : 1 < mulBase A*n :=
    lt_of_lt_of_le (by norm_num : 1 < 10^20) ((base_large ha).trans (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨u,hu,hx,hx'⟩ := dyadic hQ
  let j := 8*u-1
  let l := 8*u
  have hj : j+1 = 8*u := by unfold j;omega
  have hm : j+1+l = 16*u := by unfold l;omega
  have hl : 2^l = ((2:ℕ)^u)^8 := by unfold l; rw [Nat.mul_comm,pow_mul]
  have hl₂ : 2^l = (((2:ℕ)^u)^2)^4 := by rw [hl];ring
  have : Nonempty α := ⟨φ (Classical.arbitrary _)⟩
  obtain ⟨μ,ν,h⟩ := ideal_exists φ
  have h₀ := B.loss_nonneg μ ν X φ π hπ hi hφ
  obtain ⟨hd,hh⟩ := base_bounds μ ν φ h h₀ ((A*n:ℕ):ℝ) (card_ratio α I hα)
  have hv := value_margin hπ hi hφ h hL hd hx (show j+1 ≤ 16*u by omega)
  obtain ⟨S,hS,hmove⟩ := B.near_periods π hπ μ X hi j _ (1/4000000) (by norm_num)
    (hv.trans_le (add_le_add le_rfl (period_margin hL hx hj)))
  obtain ⟨R,hR,hlight⟩ := trim μ hL hh hC hH
  have hpack := pack hπ hi μ (j+1+l) (margin_pos u) (exp_margin u)
    (value_margin hπ hi hφ h hL hd hx hm.le)
  refine ⟨μ,S,R,j,l,expansion^(j+1+l)+expansion^(j+1+l),bits u,?_,hj,?_,?_,
    popular μ hL hh hC hS,?_,hR,hlight,?_,class_bound hx',?_,hpack⟩
  · linarith only [card_ratio H I hH,hh]
  · rw [hl₂]; exact Nat.pow_le_pow_left hx _
  · rw [hl₂]; exact Nat.pow_le_pow_left hx' _
  · intro a b h₁ h₂
    refine (hmove a b h₁ h₂).mono ?_ (by norm_num)
    exact (Nat.pow_le_pow_right (by unfold expansion;decide) (Nat.le_add_right (j+1) l)).trans
      (Nat.le_add_right _ _)
  · rw [hm]
    exact radius_budget ha hx'
  rw [hl]
  exact enough_leaves ha hn hx

end Record

theorem records : Records := by
  intro A ha
  refine ⟨Record.budget A,Record.budget_pos ha,?_⟩
  intro n hn I H V α _ _ _ _ _ _ B π hπ X hi φ hφ hα hH
  obtain ⟨μ,S,R,j,l,t,J,_,_,_,_,h⟩ := Record.witness ha hn B π hπ X hi φ hφ hα hH
  exact ⟨μ,S,R,j,l,t,J,h⟩

#print Records
#print axioms Record.witness
#print axioms records
end Cyclic.Orders.NearFour.Metric
end
