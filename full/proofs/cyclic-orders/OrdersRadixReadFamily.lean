import OrdersRadixFamilyRows

/-! Select the dense domain before the probability law. For any
law supported there, the comparison holds throughout one event of
probability at least 99 percent. All rates are independent of the moduli. -/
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


theorem read_family [NeZero p] (hn : 2 ≤ n) (hd : eps (a*n) ≤ pr D)
    (hh : ∀ i, Genuine (H i) D (axis i))
    (hw : (∑ i, ∑ t, ((H i).depth t + 1)) ≤ U*n^2) :
    let B := lengthRate a r (U+2)
    ∃ E : Point (ZMod p) → Prop, (∀ s, E s → D s) ∧ eps (density a r*n) ≤ pr E ∧
      ∀ μ : Law (Point (ZMod p)), (∀ s, 0 < μ.mass s → E s) →
      ∃ S : Point (ZMod p) → Prop, 99/100 ≤ μ.probability S ∧ (∀ s, S s → E s) ∧
        Nonempty (FamilyRows U (blockCost a r B) (spatialRate a r B)
          (nameRate a r (U+2)) H axis S) := by
  obtain ⟨_,hc,P,_,hP,E,M,hM,hr⟩ := read_near hn hd hh hw
  let _ : Fact (Nat.Prime P) := hP
  refine ⟨E,hM.1,hM.2.1,?_⟩
  intro μ hμ
  obtain ⟨z,S,hm,hs,h⟩ := hr μ hμ
  exact ⟨S,hm,hs,h.family hc⟩

#print axioms read_family

end Cyclic.Orders.Joint.Radix
end
