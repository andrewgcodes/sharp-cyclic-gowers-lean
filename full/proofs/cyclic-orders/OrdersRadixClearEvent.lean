import OrdersRadixCommonCut

/-! Start on any successful event and keep its original law.
One fixed offset gives every row a common margin on the retained
event, losing at most one hundredth of the total mass. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {m n U k : ℕ} {Ω I : Type} [Fintype Ω] [Fintype I]


lemma cut_budget (hn : 1 ≤ n) (hw : Fintype.card I ≤ U*n^k) :
    100*Fintype.card I ≤ 2^((U+k+7)*n) := by
  have he : Fintype.card I ≤ 2^((U+k)*n) := by
    exact_mod_cast (ArrayLift.DyadicBound.natural hn hw).2
  refine (Nat.mul_le_mul (by decide : 100 ≤ 2^7) he).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  simp only [Nat.add_mul]
  omega

theorem restrict_clear (μ : Law Ω) (S : Ω → Prop) (f : Ω → I → ℝ)
    (hn : 1 ≤ n) (hw : Fintype.card I ≤ U*n^k) :
    ∃ a : ℝ, |a| ≤ 1 ∧ ∃ T : Ω → Prop, μ.probability S - 1/100 ≤ μ.probability T ∧
      (∀ x, T x → S x) ∧ ∀ x, T x → ∀ j, ClearAt a (f x j) (eps ((U+k+9)*n)) := by
  let m : ℕ := 2^((U+k+7)*n)
  obtain ⟨i,hi⟩ := common_cut μ f (by positivity : 0 < m) (cut_budget hn hw)
  have hc : eps ((U+k+9)*n) ≤ clearance m := by
    have he : clearance m = eps (2+(U+k+7)*n) := by
      simp only [clearance,m,eps,Nat.cast_pow,Nat.cast_ofNat,pow_add]
      norm_num
    rw [he]
    apply Sharp.Select.eps_mono
    simp only [Nat.add_mul]
    omega
  let T := fun x => S x ∧ ¬misses f i x
  refine ⟨seam i,seam_bound i,T,?_,fun _ h => h.1,?_⟩
  · rw [sub_le_iff_le_add]
    refine le_trans ?_ (add_le_add le_rfl hi)
    unfold Law.probability
    rw [← Law.avg_add]
    refine μ.avg_mono fun x _ => ?_
    by_cases h : misses f i x <;> by_cases hx : S x <;> simp [T,h,hx]
  intro x hx j
  have hh : ClearAt (seam i) (f x j) (clearance m) :=
    Classical.byContradiction fun h => hx.2 ⟨j,h⟩
  exact ⟨hc.trans hh.1,hh.2.trans (sub_le_sub_left hc _)⟩

#print axioms cut_budget
#print axioms restrict_clear

end Cyclic.Orders.Joint.Radix
end
