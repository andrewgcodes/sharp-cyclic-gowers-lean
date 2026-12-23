import OrdersRadixSpatialRows

/-! The original common prime and measurement are fixed before
the sampling law is specified. Every admissible law then has one
progression with simultaneous row recovery at the stated distance. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Rebase (Low visit)
open NearFour.Sweep (Seed site)
open ArrayLift (Placement JointReadout placedCost placedRate selected)
variable {P p K A B T m n : ℕ}
variable {W : Low p → ZMod P → ℂ} {ι : Type} {v : ι → ZMod P} {u : ι → Low p}
variable {U L : ℕ} {z : Seed P} {x b b' : Low p} {w : ι → ZMod P} {ε : ℝ}
open Sharp (eps)
open Response (Point)
variable {a r j : ℕ} {width : Fin r → ℕ} {axis : Fin r → Fin 3}
  {q : (i : Fin r) → Low p → Fin (width i) → ℝ} {E : Point (ZMod p) → Prop}
  {M : Measurements p P width}
open Cube (pr)
variable {H : Fin r → Table p n} {D : Point (ZMod p) → Prop}


theorem read_near [NeZero p] (hn : 2 ≤ n) (hd : eps (a*n) ≤ pr D)
    (hh : ∀ i, Genuine (H i) D (axis i))
    (hw : (∑ i, ∑ t, ((H i).depth t + 1)) ≤ U*n^2) :
    let j := (U+2)*n
    let B := lengthRate a r (U+2)
    sampleLength a r n j ≤ 2^(B*n) ∧
    Fintype.card (Names a r n j) ≤ 2^(nameRate a r (U+2)*n) ∧
    ∃ P : ℕ, sampleLength a r n j ≤ P ∧ ∃ hP : Fact (Nat.Prime P),
      let _ : Fact (Nat.Prime P) := hP
      ∃ (E : Point (ZMod p) → Prop) (M : Measurements p P (fun i => (H i).width)),
        Ready M a n j axis (fun i => (H i).targets) D E ∧
        ∀ μ : Law (Point (ZMod p)), (∀ x, 0 < μ.mass x → E x) →
        ∃ (z : Seed P) (S : Point (ZMod p) → Prop), 99/100 ≤ μ.probability S ∧
          (∀ x, S x → E x) ∧ SpatialRows H axis M a U B j z S := by
  have hw' : (∑ i, (H i).width) ≤ U*n^2 := by simpa only [Table.width_eq] using hw
  obtain ⟨hl,hc,P,hp,hP,E,M,hM,hr⟩ := read_rows hn hd hh hw
  let _ : Fact (Nat.Prime P) := hP
  refine ⟨hl,hc,P,hp,hP,E,M,hM,?_⟩
  intro μ hμ
  obtain ⟨z,S,hm,hs,ht⟩ := hr μ hμ
  have hb : 1 ≤ lengthRate a r (U+2) := by unfold lengthRate; omega
  exact ⟨z,S,hm,hs,spatial_rows hM.2.2.1 (by omega) hb hl hw' ht⟩

#print axioms read_near

end Cyclic.Orders.Joint.Radix
end
