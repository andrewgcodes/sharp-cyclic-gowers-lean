import OrdersOrderedTransfer
import OrdersOrderedProduct

/-!
# Ordered and split tables for sparse rank

The tag parameter `l` counts bits. The input law is uniform, at threshold
`Sharp.eps l`. Every tail error is one error on whole output functions,
which permits taking all free-coordinate differences at once.

* `OrdersOrderedBasic`, `OrdersOrderedLift`, `OrdersOrderedDummy` and
  `OrdersOrderedProduct` give the table calculus and its bilinear model.
* `Graph.model` obtains a total extension from approximate quadruples.
  In `Graph.records_count` an alternating chain records a free starting
  point and one representation per popular difference. The horizontal
  sum recovers the starting point within each fibre. Thus `Graph.pack`
  costs a bounded radius even when the error sets grow rapidly.
* `B.promote` and `B.restricted` collide the first tags, then apply the
  atom principle to differences at a fixed reference slice.
* `B.transpose` prunes the outer index before using `many_quads`, so an
  extension chosen anywhere in the retained set still has many witnesses.
-/

namespace Cyclic.Orders.Ordered

#check snocTable_ok
#print axioms snocTable_ok
#check snocTable_err
#print axioms snocTable_err
#check bottom_iff_product
#print axioms bottom_iff_product
#check B.replace_bottom
#print axioms B.replace_bottom
#check A.fix
#print axioms A.fix
#check B.fix
#print axioms B.fix
#check D.fix
#print axioms D.fix
#check E.fix
#print axioms E.fix
#check Graph.model
#print axioms Graph.model
#check A.atom
#print axioms A.atom
#check A.vanish
#print axioms A.vanish
#check A.extend
#print axioms A.extend
#check A.mixed
#print axioms A.mixed
#check B.atom
#print axioms B.atom
#check B.extend
#print axioms B.extend
#check B.restricted
#print axioms B.restricted
#check B.promote
#print axioms B.promote
#check B.transpose
#print axioms B.transpose

end Cyclic.Orders.Ordered
