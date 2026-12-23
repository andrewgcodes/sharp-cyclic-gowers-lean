import OrdersPartnersSlice
import OrdersGowersSlice
import OrdersControlTwist

noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Finset MeasureTheory Filter Topology Sharp.Vertical
open Sharp (Torus Ext Z)
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false


open Module
open Sharp (eps)

/-- A popular pure mode on the whole group bounds the rank lost
when imposing commutation modulo the kernel of its character. -/
theorem cut_from_mode (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d n r : ℕ} {G : Model d} {N U : Submodule ℚ (VecQ d)}
      (A : Frame G N r) (χ : Z r) (F : G.Readout),
      2 ≤ n → (∀ x, ‖F x‖ ≤ 1) → G.CentralizesSecond U →
      (∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace N) →
      eps n ≤ ‖G.meanCube (k+1) (A.mode F χ)‖ →
      ∃ V ≤ U, finrank ℚ (VecQ d ⧸ V) ≤ finrank ℚ (VecQ d ⧸ U) + C*n^C ∧
        G.CommInto V U (A.ker χ) := by
  obtain ⟨C,hC,hr⟩ := mix_rank k hk
  refine ⟨C,hC,?_⟩
  intro d n r G N U A χ F hn hf hc hu he
  obtain ⟨u⟩ := G.columns U
  have hne : ∃ z, A.mode F χ z ≠ 0 := by
    by_contra! hz
    have hzero : G.meanCube (k+1) (A.mode F χ) = 0 := by
      simp [Model.meanCube,Model.mixed,Model.productAt,hz]
    rw [hzero,norm_zero] at he
    exact (by unfold eps; positivity : 0 < eps n).not_ge he
  obtain ⟨M,B,θ,hM,V,hVU,hv,hk'⟩ := A.twist χ u hu F hne
  obtain ⟨q,_,hq⟩ := restrict hk A χ u F hc hu
  have hh := hr (F := fun w t => A.mode F χ (G.project (G.mul (q w)
      (G.exp (extendQ u.φ t))))) hn (fun w => hM (q w))
    (fun w t => A.action.mode_bound F hf χ _) (he.trans hq)
  exact ⟨V,hVU,hv.trans (Nat.add_le_add_left hh _),hk'⟩

#print axioms cut_from_mode

end Cyclic.Orders.Nil.Slice
end
