import OrdersApexTop
import OrdersApexPeriod
import OrdersApexLie
import OrdersApexHaar
import OrdersBlocksPrime
import OrdersLayers

/-! The joint Haar profile charges a finite prime menu by the number
of blocks. The lift preserves that exponent. For the converse the
competitors may choose either height and either metric, and their
curves need not be periodic. -/
noncomputable section
namespace Cyclic.Orders.Goal
open Nil
set_option autoImplicit false
variable {s : ℕ}

def SharpDimension (s : ℕ) : Prop :=
  ExactUpper s ∧ LeastTarget s (s-2) false ∧ PeriodicLower s ∧ OptimalDimension s ∧
    CurveLower EitherHeight s ∧
    IsLeast {e : ℝ | CurveAttainable EitherHeight s e} ((s-2 : ℕ):ℝ)

theorem sharp_dimension_of_upper (hs : 2 ≤ s) (h : ExactUpper s) : SharpDimension s :=
  ⟨h,Target.exact_period hs h,periodic_lower_all hs,optimal_of_upper hs h,
    either_dimension hs,least_curve_exponent hs h⟩

theorem sharp_dimension_two : SharpDimension 2 := sharp_dimension_of_upper le_rfl exact_upper_two

theorem sharp_dimension_of_haar (hs : 2 ≤ s) (hh : HaarBoundExact (s-1))
    (hq : Balance.Qualitative s) : SharpDimension s :=
  sharp_dimension_of_upper hs (Transfer.sharp_transfer hs (blocks_prime hs hh hq))

theorem sharp_dimension_of_sparse (hs : 2 ≤ s)
    (h : ∀ j, 1 ≤ j → j < s → ExactSparse j)
    (hq : Balance.Qualitative s) : SharpDimension s :=
  sharp_dimension_of_haar hs (haar_bound_exact _ (by omega)
    (fun j hj hjs => h j hj (by omega))) hq

#print SharpDimension
#print axioms sharp_dimension_two
#print axioms sharp_dimension_of_haar
#print axioms sharp_dimension_of_sparse
end Cyclic.Orders.Goal
end
