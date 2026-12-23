import OrdersRadixOrbitTest

/-! The direction list and its widths determine a single comparison
model. The number of allowed offsets never enters its dimension.
Every use keeps the same label on the original physical triples. -/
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
variable {ι : Type} {J D₀ : ℕ} {bits : ι → ℕ}


def offsets [Fintype ι] (b : Point (ZMod p)) (w : ι → Point (ZMod p)) (bits : ι → ℕ)
    (d : {z : ι → ℤ // ∀ i, (z i).natAbs ≤ 2^(bits i)}) :=
  wideOffset b w d.val

theorem FamilyRows.wide_test [NeZero p] [Fintype ι] (Q : FamilyRows U C L K H axis S)
    (hn : 1 ≤ n) (hi : Fintype.card ι ≤ J*n) (hb : ∑ i, bits i ≤ D₀*n^2)
    (b : Point (ZMod p)) (w : ι → Point (ZMod p)) :
    OrbitTest (packedCost r U C (D₀+J)) (chainRate 3 (C+(D₀+J))+L)
      H axis S Q.label (offsets b w bits) := by
  obtain ⟨m,_,c,R,hr⟩ := Q.wide_rows hn hi hb b w
  refine Q.orbit_test hn R (offsets b w bits) ?_
  intro N _ v x y h d
  exact hr N v x y h d.val d.property

#print axioms FamilyRows.wide_test

end Cyclic.Orders.Joint.Radix
end
