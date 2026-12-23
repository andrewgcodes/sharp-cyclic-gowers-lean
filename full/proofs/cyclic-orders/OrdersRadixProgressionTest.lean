import OrdersRadixWideTest

/-! The reference and all extra shifts of a long progression
are tested on a single orbit. The real positions and the labels
are those of the original measured triples. -/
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
open ArrayLift (selected)


def positions (h : ℕ) (b g : Point (ZMod p)) (w : Fin m → Point (ZMod p))
    (i : {q : ℤ // q.natAbs ≤ 2^h} × Option (Fin m)) :=
  b + i.1.val • g + selected w i.2

theorem FamilyRows.progression_test [NeZero p] (Q : FamilyRows U C L K H axis S)
    (hn : 1 ≤ n) (hm : m ≤ J*n) (D₀ : ℕ) (b g : Point (ZMod p))
    (w : Fin m → Point (ZMod p)) :
    OrbitTest (packedCost r U C (D₀+(J+1))) (chainRate 3 (C+(D₀+(J+1)))+L)
      H axis S Q.label (positions (D₀*n^2) b g w) := by
  obtain ⟨e,_,c,R,hr⟩ := Q.progression hn hm D₀ b g w
  refine Q.orbit_test hn R (positions (D₀*n^2) b g w) ?_
  intro N _ v x y h i
  exact hr N v x y h i.1.val i.1.property i.2

def AllOffsets (U C L : ℕ) (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (S : Point (ZMod p) → Prop) (label : Point (ZMod p) → Fin (2^(K*n))) :=
  (∀ (I : Type) [Fintype I] (J D₀ : ℕ) (e : I → ℕ),
    Fintype.card I ≤ J*n → (∑ i, e i) ≤ D₀*n^2 →
    ∀ (b : Point (ZMod p)) (w : I → Point (ZMod p)),
      OrbitTest (packedCost r U C (D₀+J)) (chainRate 3 (C+(D₀+J))+L)
        H axis S label (offsets b w e)) ∧
  (∀ m J D₀ : ℕ, m ≤ J*n → ∀ (b g : Point (ZMod p)) (w : Fin m → Point (ZMod p)),
    OrbitTest (packedCost r U C (D₀+(J+1))) (chainRate 3 (C+(D₀+(J+1)))+L)
      H axis S label (positions (D₀*n^2) b g w))

theorem FamilyRows.all_offsets [NeZero p] (Q : FamilyRows U C L K H axis S) (hn : 1 ≤ n) :
    AllOffsets U C L H axis S Q.label := by
  constructor
  · intro I _ J D₀ e hi hb b w
    exact Q.wide_test hn hi hb b w
  intro m J D₀ hm b g w
  exact Q.progression_test hn hm D₀ b g w

#print axioms FamilyRows.progression_test
#print axioms FamilyRows.all_offsets

end Cyclic.Orders.Joint.Radix
end
