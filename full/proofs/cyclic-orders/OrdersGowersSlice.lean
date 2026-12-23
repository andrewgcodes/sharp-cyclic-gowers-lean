import OrdersGowersSliceCS
import OrdersGowersSliceDiagonal
import OrdersGowersPure

/-! Mixed pure slices at an arbitrary central weight. The same
constant as for a single section suffices. -/
noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Sharp MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false
variable {r a k : ℕ} {M : Twist.IMat r} {B : Vec r → Vec r → ℝ}
  {θ : Z r → ℂ} {F : Vertex a → Vec r → ℂ} {f : Vec r → ℂ}


theorem mix_rank (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n r : ℕ} {M : Twist.IMat r} {B : Vec r → Vec r → ℝ}
      {θ : Z r → ℂ} {F : Vertex (k+1) → Vec r → ℂ}, 2 ≤ n →
      (∀ w, Twist.Conditions M B θ (F w)) → (∀ w x, ‖F w x‖ ≤ 1) →
      eps n ≤ ‖mix (k+1) F‖ → M.rank ≤ C*n^C := by
  obtain ⟨C,hC,hr⟩ := pure_rank k hk
  refine ⟨C,hC,?_⟩
  intro n r M B θ F hn hF hb he
  obtain ⟨w,hw⟩ := choose_diagonal (by omega) hF
  exact hr hn (hF w) (hb w) ((he.trans hw).trans (diagonal_le hk (hF w)))

#print axioms linear_cancel
#print axioms mix_rank

end Cyclic.Orders.Nil.Slice
end
