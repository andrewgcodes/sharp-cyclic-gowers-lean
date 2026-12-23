import PartnersRankGrowth
import NetworkRankCommon

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Rank
open Counting Cube Denom.Exact
set_option autoImplicit false

/-- The sharp derivative-row bound. The radial hypothesis enters
through the network reduction. Mixed compression is used first with
zero error on individual functions, then with a shared matrix error list. -/
theorem rows_rank (mixed : Mixed) (hrad : Gowers.Rank.Radial) : RowsRank :=
  rows_of_common mixed (Network.common_input_rank hrad)

#print axioms individual
#print axioms rows_rank

end Cyclic.Partners.Rank
end
