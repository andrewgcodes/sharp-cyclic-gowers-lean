import OrdersRadixGroupDigits

/-! Choose one family for the full list of directions.
The digit positions depend on the widths and directions only.
Neither a numerical address nor a live slope has been fixed. -/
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
open ArrayLift (digitLine liftLine liftLine_exact sampleLine depth_line lift_exponent)
open NearFour.Exact (center)
variable [NeZero p]
variable {I : Type} [Fintype I] {J D₀ : ℕ} {bits : I → ℕ}


theorem FamilyRows.wide_rows (Q : FamilyRows U C L K H axis S) (hn : 1 ≤ n)
    (hi : Fintype.card I ≤ J*n) (hb : ∑ i, bits i ≤ D₀*n^2)
    (b : Point (ZMod p)) (w : I → Point (ZMod p)) :
    ∃ m ≤ (D₀+J)*n, ∃ c : Fin m → Point (ZMod p),
      ∃ R : PeriodicFamily Q.family (D₀+J) (offsetLift b c),
      ∀ (N : ℕ) [NeZero N] (v : ZMod N →+ Point (ZMod p)) (x y : ZMod N),
      PeriodicNear R v L x y → ∀ z : I → ℤ, (∀ i, (z i).natAbs ≤ 2^(bits i)) →
        let s := wideOffset b w z
        S (s+v x) → S (s+v y) → Q.label (s+v x) = Q.label (s+v y) →
        RowsClose H axis (s+v x) (s+v y) := by
  obtain ⟨m,hm,c,hc⟩ := place_box hn hi hb w
  obtain ⟨R,hr⟩ := Q.offset_rows hn hm b c
  refine ⟨m,hm,c,R,?_⟩
  intro N _ v x y h z hz
  obtain ⟨d,hd,he⟩ := hc z hz
  simpa only [he b] using hr N v x y h d hd

#print axioms FamilyRows.wide_rows

end Cyclic.Orders.Joint.Radix
end
