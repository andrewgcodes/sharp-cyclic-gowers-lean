import OrdersApexFinish
import OrdersApexPureScale
import OrdersReturn
import OrdersGowersQualitative

/-! Apply the exact sparse rank theorem. The compact estimates now
have no inputs. The cyclic conclusion assumes only the qualitative
prime theorem, which is also discharged here in orders two to four. -/
noncomputable section
namespace Cyclic.Orders
open Sharp MeasureTheory Module Toral
open scoped Classical Toral.FiniteFactor
set_option autoImplicit false

theorem torus_rank_sharp (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : Torus d → ℂ, AEStronglyMeasurable f (haar d) →
      (∀ᵐ x ∂haar d, ‖f x‖ ≤ 1) → δ ≤ torusU s f →
      ∃ W : Submodule ℚ (VecQ d), (finrank ℚ W:ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        (δ/2)^C ≤ rationalMass f W :=
  torus_rank_exact s hs (fun j _ _ => Return.exact_sparse j)

theorem torus_product_sharp (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} {B : Type} [AddCommGroup B] [Fintype B]
      [MeasurableSpace B] [MeasurableSingletonClass B] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : Torus d × B → ℂ, AEStronglyMeasurable f ((haar d).prod (finiteHaar B)) →
      (∀ᵐ x ∂(haar d).prod (finiteHaar B), ‖f x‖ ≤ 1) →
      δ^(2^s:ℕ) ≤ ‖avg ((haar d).prod (finiteHaar B)) s f‖ →
      ∃ W : Submodule ℚ (VecQ d), (finrank ℚ W:ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        (δ/2)^C ≤ ∫ y, rationalMass (fun x => f (x,y)) W ∂finiteHaar B :=
  torus_product_exact s hs (fun j _ _ => Return.exact_sparse j)

namespace Nil.Slice
open Sharp.Vertical

theorem mode_rank_sharp (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d r m : ℕ} {G : Model d} {N U : Submodule ℚ (VecQ d)}
      (A : Frame G N r) (χ : Z r) (u : Columns G U m) (F : G.Readout),
      (∀ x, ‖F x‖ ≤ 1) → G.CentralizesSecond U →
      (∀ x y, G.log x ∈ realSpace U → G.log (G.comm x y) ∈ realSpace N) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      δ^(2^(k+1):ℕ) ≤ ‖G.meanCube (k+1) (A.mode F χ)‖ →
      ∃ M : Sharp.Twist.IMat m,
        (∀ i j, (M i j:ℝ) = A.sliceForm χ u (axis i 1) (axis j 1)) ∧
        (M.rank:ℝ) ≤ C * Real.logb 2 (2/δ)^(k-1) :=
  mode_rank_exact k hk (fun j _ _ => Return.exact_sparse j)

end Nil.Slice
open Nil

theorem sharp_dimension_of_qualitative {s : ℕ} (hs : 2 ≤ s) (hq : Balance.Qualitative s) :
    Goal.SharpDimension s :=
  Goal.sharp_dimension_of_sparse hs (fun j _ _ => Return.exact_sparse j) hq

theorem sharp_dimension_le_four {s : ℕ} (hs : 2 ≤ s) (hu : s ≤ 4) :
    Goal.SharpDimension s :=
  sharp_dimension_of_qualitative hs (Balance.qualitative_of_le_four hs hu)

#print axioms torus_rank_sharp
#print axioms torus_product_sharp
#print axioms Nil.Slice.mode_rank_sharp
#print axioms sharp_dimension_of_qualitative
#print axioms sharp_dimension_le_four
end Cyclic.Orders
end
