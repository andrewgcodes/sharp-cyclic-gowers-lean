import OrdersRectifyBoundary

/-! Use a one-sided box of base points. Their sums and translates
stay in the symmetric outer box, without a metric assumption on
the target group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}

open Cube (pr)
variable {I : Type} [Fintype I]

omit [Fintype I] in
lemma base_inj (H : I → ℕ) : Function.Injective (base (H:=H)) := by
  intro x y e
  exact funext fun i => Fin.ext (Int.ofNat_injective (congrFun e i))

omit [Fintype I] in
lemma inside (H N : I → ℕ) {x : I → ℤ} (hx : Within N x) (y : Sample H)
    (hy : Core H N y) : ∃ z : Sample H, base z = x + base y := by
  have h (i : I) : ∃ a : Fin (H i+1), (a.val:ℤ) = x i + (y i).val := by
    have hh := not_or.mp (hy i)
    have h₁ := hh.1
    have h₂ := hh.2
    rw [Fin.val_rev] at h₂
    have hi := hx i
    exact ⟨⟨(x i + (y i).val).toNat,by omega⟩,by dsimp;omega⟩
  choose z hz using h
  exact ⟨z,funext hz⟩

theorem translation (H N : I → ℕ) (hN : ∀ i, 200*Fintype.card I*N i ≤ H i)
    {x : I → ℤ} (hx : Within N x) : Shift (base (H:=H)) x := by
  choose! f hf using inside H N hx
  intro P
  have h : pr (fun y : Sample H => P (x+base y) ∧ Core H N y) ≤
      pr (fun y : Sample H => P (base y)) := by
    rw [Cube.pr_num,Cube.pr_num]
    apply div_le_div_of_nonneg_right _ (Counting.size_nonneg _)
    apply Counting.num_inj f
    · intro y hy
      rw [hf y hy.2]
      exact hy.1
    intro y z hy hz he
    apply base_inj H
    exact add_left_cancel ((hf y hy.2).symm.trans ((congrArg base he).trans (hf z hz.2)))
  apply le_trans _ ((Cube.union_bound _ _).trans (add_le_add h (boundary_mass H N hN)))
  exact Cube.pr_mono (fun y hy => or_iff_not_imp_right.mpr fun hh => ⟨hy,of_not_not hh⟩)

theorem region (T H N : I → ℕ)
    (hT : ∀ i, N i + 2*H i ≤ T i) (hN : ∀ i, 200*Fintype.card I*N i ≤ H i) :
    Region (Within T) (Within N) (base (H:=H)) := by
  refine ⟨?_,?_,?_,?_,?_,fun _ hx => translation H N hN hx⟩
  · exact fun x hx i => (hx i).trans (by have := hT i;omega)
  · intro x i
    unfold base
    have := hT i
    omega
  · intro x y i
    simp only [base,Pi.add_apply]
    have := hT i
    omega
  · intro x hx y i
    simp only [base,Pi.add_apply]
    have := hT i
    have := hx i
    omega
  intro x hx y z i
  simp only [base,Pi.add_apply]
  have := hT i
  have := hx i
  omega

#print axioms region
end Cyclic.Orders.Joint.Rectify
end
