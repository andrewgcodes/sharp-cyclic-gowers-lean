import OrdersRadixReliable

/-! The domain is chosen before the law. The same measured
family and its label remain valid when a common cut is selected
for the actual row congruences. -/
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
open NearFour.Exact.Pivot (signed signed_bound recombine)
variable {K L : ℕ} {x y : Point (ZMod p)}
variable {Λ : Type} {label : Point (ZMod p) → Λ}
open ArrayLift (Whole)
variable {f : Point (ZMod p) → Row H → ℝ} {c : Λ → Row H → ℝ}
variable {ε : ℝ} {T : Point (ZMod p) → Prop}


def FamilyRows.restrict (Q : FamilyRows U C L K H axis S) (ht : ∀ x, T x → S x) :
    FamilyRows U C L K H axis T where
  family := Q.family
  label := Q.label
  compare x y hx hy := Q.compare x y (ht x hx) (ht y hy)

theorem select_rows [NeZero p] (hn : 2 ≤ n) (hd : eps (a*n) ≤ pr D)
    (hh : ∀ i, Genuine (H i) D (axis i))
    (hw : (∑ i, ∑ j, ((H i).depth j + 1)) ≤ U*n^2)
    (hc : RowCongruence H axis D label f c) :
    let B := lengthRate a r (U+2)
    ∃ E : Point (ZMod p) → Prop, (∀ s, E s → D s) ∧ eps (density a r*n) ≤ pr E ∧
      ∀ μ : Law (Point (ZMod p)), (∀ s, 0 < μ.mass s → E s) →
      ∃ T : Point (ZMod p) → Prop, 98/100 ≤ μ.probability T ∧ (∀ s, T s → E s) ∧
        Nonempty (Reliable U (blockCost a r B) (spatialRate a r B)
          (nameRate a r (U+2)) H axis T label f c) := by
  obtain ⟨E,he,hm,hr⟩ := read_family hn hd hh hw
  refine ⟨E,he,hm,?_⟩
  intro μ hμ
  obtain ⟨S,hs,hs',⟨Q⟩⟩ := hr μ hμ
  obtain ⟨b,hb,T,ht,hi,hclear⟩ := clear_rows μ S hs (by omega) hw f
  have hte (x) (hx : T x) := hs' x (hi x hx)
  refine ⟨T,ht,hte,⟨⟨Q.restrict hi,?_,b,hb,hclear⟩⟩⟩
  exact fun x hx => hc x (he x (hte x hx))

#print axioms FamilyRows.restrict
#print axioms select_rows

end Cyclic.Orders.Joint.Radix
end
