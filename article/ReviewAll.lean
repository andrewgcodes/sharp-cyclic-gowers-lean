import OrdersPaper
import OrdersMalcevTraditional
import OrdersProjection
import DirectRank
import ReadTheorem
import CubeDual

/-! Formal statements corresponding to Sharp dimension bounds for cyclic Gowers norms.
The proof routes and the scope of the comparison are described in README.md. -/

-- Theorem 1.1 and Corollary 1.2.
#check Cyclic.Orders.optimal
#print axioms Cyclic.Orders.optimal
#print Cyclic.Orders.Nil.Malcev.Attainable
#print Cyclic.Orders.Nil.Malcev.External
#check Cyclic.Orders.Nil.Malcev.minimum
#print axioms Cyclic.Orders.Nil.Malcev.minimum
#print axioms Cyclic.Orders.Nil.Malcev.traditional_lower

-- Theorems 1.3 and 1.4, and the finite input used in Proposition 7.2.
#print axioms Cyclic.Orders.sharp_projection
#print axioms Cyclic.Orders.torus_product_sharp
#print axioms Cyclic.Orders.Return.table_rank
#check Cyclic.Orders.Return.rank_of_spectral_lines
#print axioms Cyclic.Orders.Return.rank_of_spectral_lines

-- The explicit moment, compact lattice quotients and distinct cosets.
#print Cyclic.Orders.Review.moment
#check Cyclic.Orders.Review.sharp_dimension
#check Cyclic.Orders.Review.sharp_exponent
#print axioms Cyclic.Orders.Review.sharp_dimension
#print axioms Cyclic.Orders.Review.sharp_exponent

-- A sufficient condition for the dual estimate on affine pullbacks.
-- This check starts with membership in the hull of cubic convolutions.
#print Cyclic.Gowers.CubeBall
#check Cyclic.Gowers.CubeBall.affine
#check Cyclic.Gowers.CubeBall.affine_bound
#print axioms Cyclic.Gowers.CubeBall.affine_bound
