import OrdersCrossingAlong

/-! A pivot uses seven translations and progression
steps in total. The modulation parameter enters only as
a scalar inside the filter. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
open NearFour.Exact (InBox)
open Cyclic.Orders.Flag (box_neg box_sub box_mono)
variable {p r e L H T N : ℕ} {U : Fin e → ZMod p}
variable {x y a b z : ZMod p}
open Cyclic.Orders.NearFour.Sweep (site)
variable {v w : X p (r+2)} {d : Draw p} {q : ZMod p}


def sources (d : Draw p) (q : ZMod p) : Finset (ZMod p) :=
  [q,d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2].toFinset

def recorded (U : Fin e → ZMod p) (d : Draw p) (q : ZMod p) :=
  ∀ z ∈ sources d q, z ∈ Set.range U

lemma sources_card (d : Draw p) (q : ZMod p) : (sources d q).card ≤ 7 := by
  unfold sources
  exact List.toFinset_card_le _

lemma recorded.probe (h : recorded U d q) (hn : N ≤ 2^L) (l : Fin N) :
    InBox U (L+1) (site d.2.2.2.2.2 l) := by
  unfold site
  exact box_sum (listed (h _ (by simp [sources])))
    (listed_multiple (h _ (by simp [sources])) (l.isLt.le.trans hn))

variable [Fact (Nat.Prime p)]

lemma recorded.sample (h : recorded U d q) (ht : T ≤ 2^L) (hn : N ≤ 2^L)
    (l : Fin N) (a : Fin T) : InBox U (L+2) (sampleSite d l a) := by
  unfold sampleSite
  refine box_sum (h.probe hn l) (box_mono ?_ (Nat.le_succ L))
  exact listed_multiple (h _ (by simp [sources])) (a.isLt.le.trans ht)

lemma recorded.sample_shift (h : recorded U d q) (ht : T ≤ 2^L) (hn : N ≤ 2^L)
    (l : Fin N) (a : Fin T) : InBox U (L+3) (sampleSite d l a + d.2.1) :=
  box_sum (h.sample ht hn l a) (listed (h _ (by simp [sources])))

#print axioms sources_card
#print axioms recorded.probe
#print axioms recorded.sample
#print axioms recorded.sample_shift

end Cyclic.Orders.Joint.Crossing
end
