import OrdersNecessity
import OrdersBlocksPrime
import OrdersLayers
import OrdersReturn
import OrdersApexTop
import OrdersApexHaar
import OrdersApexLie
import OrdersGowersQualitative

/-! Sharp dimension. The sparse rank, layer profiles and lower
bound are unconditional. The upper implication uses the qualitative
prime inverse at the very same order. -/
noncomputable section
namespace Cyclic.Orders
open Nil
set_option autoImplicit false

theorem haar_profile (k : ℕ) (hk : 1 ≤ k) : HaarBoundExact k :=
  haar_bound_exact k hk (fun j _ _ => Return.exact_sparse j)

theorem haar_sharp (k : ℕ) (hk : 1 ≤ k) : Goal.ExactHaar k :=
  (haar_profile k hk).exact_haar

theorem sharp_prime {s : ℕ} (hs : 2 ≤ s) (hq : Balance.Qualitative s) :
    Transfer.BlocksPrime s :=
  blocks_prime hs (haar_profile (s-1) (by omega)) hq

theorem sharp_upper {s : ℕ} (hs : 2 ≤ s) (hq : Balance.Qualitative s) :
    Goal.ExactUpper s :=
  Transfer.sharp_transfer hs (sharp_prime hs hq)

theorem sharp_dimension {s : ℕ} (hs : 2 ≤ s) (hq : Balance.Qualitative s) :
    Goal.OptimalDimension s :=
  optimal_of_exact hs (sharp_upper hs hq)

theorem sharp_small {s : ℕ} (hs : 2 ≤ s) (hu : s ≤ 4) :
    Goal.ExactUpper s ∧ Goal.PeriodicLower s ∧ Goal.OptimalDimension s := by
  have h := sharp_upper hs (Balance.qualitative_of_le_four hs hu)
  exact ⟨h,periodic_lower s hs,optimal_of_exact hs h⟩

#print axioms Return.sparse_rank
#print axioms haar_profile
#print axioms haar_sharp
#print axioms sharp_upper
#print axioms sharp_dimension
#print axioms sharp_small
end Cyclic.Orders
end
