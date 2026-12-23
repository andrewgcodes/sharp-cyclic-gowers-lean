import OrdersRadixProgressionTest

/-! The domain is selected before the sampling law. The
successful event and one label per physical triple are then fixed
before any of the offset lists, slopes or periods are supplied. -/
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


theorem read_all [NeZero p] (hn : 2 ≤ n) (hd : eps (a*n) ≤ pr D)
    (hh : ∀ i, Genuine (H i) D (axis i))
    (hw : (∑ i, ∑ j, ((H i).depth j + 1)) ≤ U*n^2) :
    let B := lengthRate a r (U+2)
    ∃ E : Point (ZMod p) → Prop, (∀ s, E s → D s) ∧ eps (density a r*n) ≤ pr E ∧
      ∀ μ : Law (Point (ZMod p)), (∀ s, 0 < μ.mass s → E s) →
      ∃ S : Point (ZMod p) → Prop, 99/100 ≤ μ.probability S ∧ (∀ s, S s → E s) ∧
        ∃ label : Point (ZMod p) → Fin (2^(nameRate a r (U+2)*n)),
          AllOffsets U (blockCost a r B) (spatialRate a r B) H axis S label := by
  obtain ⟨E,he,hm,hr⟩ := read_family hn hd hh hw
  refine ⟨E,he,hm,?_⟩
  intro μ hμ
  obtain ⟨S,hs,hs',⟨Q⟩⟩ := hr μ hμ
  exact ⟨S,hs,hs',Q.label,Q.all_offsets (by omega)⟩

#print axioms read_all

end Cyclic.Orders.Joint.Radix
end
