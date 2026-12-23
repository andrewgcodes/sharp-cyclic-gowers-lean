import OrdersOrderedMetricTransfer
import OrdersOrderedMetricDifference

/-! Metric split tables. The tag bound, bit bound and radius remain
separate in the definitions. Metric operations use an arbitrary family of
balls, so one unit can include both an initial box and a cost allowance.

The two interfaces used downstream are the extension and transfer tools
for moving a variable behind a prefix, and the tag difference operation
for correcting a readout without applying it to uncontrolled errors.
The latter commutes with additive maps, has bounded signed support,
and preserves the table class even with arbitrary prefix-dependent tags. -/
namespace Cyclic.Orders.Coefficients

#check err_succ
#print axioms err_succ
#check table_succ
#print axioms table_succ
#check err_bounds
#print axioms err_bounds
#check table_bounds
#print axioms table_bounds
#check Table.atom
#print axioms Table.atom
#check Table.extend
#print axioms Table.extend
#check Table.restricted
#print axioms Table.restricted
#check Table.promote_mod
#print axioms Table.promote_mod
#check Table.promote
#print axioms Table.promote
#check Cut.kill
#print axioms Cut.kill
#check Cut.discard
#print axioms Cut.discard
#check Cut.apply_map
#print axioms Cut.apply_map
#check Cut.near
#print axioms Cut.near
#check Cut.regular
#print axioms Cut.regular
#check Err.difference
#print axioms Err.difference
#check Table.difference
#print axioms Table.difference

end Cyclic.Orders.Coefficients
