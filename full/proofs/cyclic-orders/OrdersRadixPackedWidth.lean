import OrdersRadixClockProjection

/-! Index the measured blocks by the product of the projection
and block indices. The extra clock contributes only one coordinate
and ensures the product has the intended step even for empty lists. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}
open ArrayLift (Depth Filtered fullGrading)
variable {N m : ℕ} {F : PairFamily p U C n axis} {v : ZMod N →+ Point (ZMod p)}
  {i : Fin r} {l : Fin (U*n)}
open ArrayLift (layerCost chainRate periodic_array Transport Observes)
variable {A : ℕ} {t : Sample m → Vec 3}
variable {u : Sample m} {s : Point (ZMod p)} {x y : ZMod N} {K L : ℕ}


def packedWidth (R : PeriodicFamily F A t) (a : Fin r × Fin (U*n)) :=
  (R a.1 a.2).dim

def packedFactors (R : PeriodicFamily F A t) : ∀ a, Model (packedWidth R a) :=
  fun a => (R a.1 a.2).model

def packedDimension (R : PeriodicFamily F A t) :=
  Nil.Interleaved.dim (clockWidth (packedWidth R))

def packedModel (R : PeriodicFamily F A t) : Model (packedDimension R) :=
  clockModel (packedFactors R) (by decide : 1 ≤ 3)

def packedCost (r U C A : ℕ) := 1 + r*U*layerCost 3 (C+A)

lemma packed_card (R : PeriodicFamily F A t) :
    packedDimension R = 1 + ∑ i, ∑ l, (R i l).dim := by
  simp only [packedDimension,clock_dimension,Fintype.sum_prod_type,packedWidth]

theorem packed_size (R : PeriodicFamily F A t) (hn : 1 ≤ n) :
    packedDimension R ≤ packedCost r U C A*n^3 := by
  rw [packed_card,packedCost,add_mul,one_mul]
  exact Nat.add_le_add (Nat.one_le_pow 3 _ hn) (periodic_size R)

lemma packed_count (R : PeriodicFamily F A t) (h : ℕ) :
    Fintype.card (Layer (packedModel R).w h) ≤
      (if h ≤ 1 then 1 else 0) + periodicLayer R h := by
  have hc := clock_layers (packedFactors R) (by decide : 1 ≤ 3) h
  rw [Fintype.sum_prod_type] at hc
  exact hc

theorem packed_profile (R : PeriodicFamily F A t) (hn : 1 ≤ n) :
    profile (packedModel R).w 4 (packedCost r U C A) n := by
  intro h hh _
  refine (packed_count R h).trans ?_
  rw [packedCost,add_mul,one_mul]
  refine Nat.add_le_add ?_ (periodic_layer R hh)
  split
  · exact Nat.one_le_pow _ _ hn
  exact Nat.zero_le _

theorem packed_fourth (R : PeriodicFamily F A t) :
    Fintype.card (Layer (packedModel R).w 4) = 0 := by
  have h := packed_count R 4
  rw [periodic_above R (by decide : 3 < 4),if_neg (by decide : ¬4 ≤ 1)] at h
  exact Nat.eq_zero_of_le_zero h

#print axioms packed_card
#print axioms packed_size
#print axioms packed_count
#print axioms packed_profile
#print axioms packed_fourth

end Cyclic.Orders.Joint.Radix
end
