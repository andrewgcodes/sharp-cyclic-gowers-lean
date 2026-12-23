import OrdersApexPure
import OrdersApexRates

/-! An integral matrix for the actual central commutator form, at
the real norm threshold. The frame and the columns are unrestricted
and may vary with the model. -/
noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Sharp (Z)
open Sharp.Vertical
set_option autoImplicit false

theorem mode_rank_exact (k : ℕ) (hk : 2 ≤ k)
    (hsparse : ∀ j, 1 ≤ j → j ≤ k → Goal.ExactSparse j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d r m : ℕ} {G : Model d} {N U : Submodule ℚ (VecQ d)}
      (A : Frame G N r) (χ : Z r) (u : Columns G U m) (F : G.Readout),
      (∀ x, ‖F x‖ ≤ 1) → G.CentralizesSecond U →
      (∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace N) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      δ^(2^(k+1):ℕ) ≤ ‖G.meanCube (k+1) (A.mode F χ)‖ →
      ∃ M : Sharp.Twist.IMat m,
        (∀ i j, (M i j:ℝ) = A.sliceForm χ u (axis i 1) (axis j 1)) ∧
        (M.rank:ℝ) ≤ C * Real.logb 2 (2/δ)^(k-1) := by
  obtain ⟨a,ha,H⟩ := mix_rank_exact k hk hsparse
  obtain ⟨C,hC,sc⟩ := scale_cube_exact a (2^(k+1)) (k-1) ha (Nat.succ_le_of_lt (by positivity))
  refine ⟨C,hC,?_⟩
  intro d r m G N U A χ u F hf hc hu δ hδ hd he
  obtain ⟨n,hn,hl,hr,_⟩ := sc δ hδ hd
  have hne : ∃ z, A.mode F χ z ≠ 0 := by
    by_contra! hz
    have hzero : G.meanCube (k+1) (A.mode F χ) = 0 := by
      simp [Model.meanCube,Model.mixed,Model.productAt,hz]
    rw [hzero,norm_zero] at he
    exact (eps_pos n).not_ge (hl.trans he)
  obtain ⟨M,hM,hconds,_⟩ := A.twist_explicit χ u (fun x y hx _ => hu x y hx) F hne
  obtain ⟨q,_,hq⟩ := restrict hk A χ u F hc hu
  have hh := H (F := fun w t => A.mode F χ (G.project (G.mul (q w)
      (G.exp (extendQ u.φ t))))) hn (fun w => hconds (q w))
    (fun w t => A.action.mode_bound F hf χ _) ((hl.trans he).trans hq)
  exact ⟨M,hM,(Nat.cast_le.mpr hh).trans hr⟩

#print axioms mode_rank_exact
end Cyclic.Orders.Nil.Slice
end
