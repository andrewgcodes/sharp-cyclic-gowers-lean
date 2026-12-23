import OrdersRadixArbitraryPairs
import OrdersFractionCompletion

/-! Use the same order on a pair of low digits as on
the two coordinates complementary to a line. A supported
pair lies in the shadow of any earlier triple set. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}
open Return.Product (Freiman)
open Response (Point supportedPairs onPairs)
open Response.TripleSlope (companion)
open Response.Refine (shadow)
variable {D E : Point (ZMod p) → Prop} {i : Fin 3} {a v : ℕ}


def pairEquiv (p : ℕ) : Low p ≃ ZMod p × ZMod p where
  toFun x := (x 0,x 1)
  invFun u := ![u.1,u.2]
  left_inv _ := funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  right_inv _ := rfl

def pairAt (i : Fin 3) (x : Point (ZMod p)) := (pairEquiv p).symm (companion i x)

def projected (D : Point (ZMod p) → Prop) (i : Fin 3) (z : Low p) :=
  shadow D i (z 0) (z 1)

def densePairs [NeZero p] (D : Point (ZMod p) → Prop) (i : Fin 3) (v : ℕ) (z : Low p) :=
  supportedPairs D i v (pairEquiv p z)

lemma projected_point {x : Point (ZMod p)} (hx : D x) (i : Fin 3) :
    projected D i (pairAt i x) := by
  exact ⟨Response.TripleSlope.entry i x,(congrArg D (Response.TripleSlope.again i x)).mpr hx⟩

lemma dense_inside [NeZero p] (he : ∀ x, E x → D x) {z : Low p}
    (hz : densePairs E i v z) : projected D i z := by
  obtain ⟨t,ht⟩ := Response.supportedPairs.inside (x:=z 0) (y:=z 1) hz
  exact ⟨t,he _ ht⟩

lemma dense_mass [NeZero p] (i : Fin 3) (h : eps n ≤ pr D) :
    eps (n+1) ≤ pr (densePairs D i (n+1)) :=
  (Response.completion_mass i h).trans_eq
    (Ordered.pr_bij (pairEquiv p) (supportedPairs D i (n+1))).symm

#print axioms projected_point
#print axioms dense_inside
#print axioms dense_mass

end Cyclic.Orders.Joint.Radix
end
