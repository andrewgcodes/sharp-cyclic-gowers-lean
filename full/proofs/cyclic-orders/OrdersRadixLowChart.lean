import OrdersRadixReadNear

/-! Set the high time to zero and retain both low generators.
On any two affine inputs this gives the required weighted degrees.
At normalized centered representatives it recovers the actual coset. -/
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
open ArrayLift (Sample Depth Filtered realWord filtered_word reduce_clocks)
open Rebase (digit digit_cast digit_real)
variable {k : ℕ} {S : ι → Low p → ZMod P → ℂ}
variable [NeZero P] [NeZero p]


def lowChart (J : JointReadout k A L n S) (t : Vec 2) :=
  realWord J.model J.first J.second J.third 0 ((p:ℝ)*t 0) ((p:ℝ)*t 1)

theorem low_filtered (J : JointReadout k A L n S) {t : Sample m → Vec 2}
    (ht : ∀ i, Depth 0 1 (fun y => t y i)) :
    Filtered J.model.w 0 (fun y => lowChart J (t y)) :=
  filtered_word J.model J.first J.second J.third (Depth.zero 0 1)
    ((ht 0).scale p) ((ht 1).scale p)

theorem low_representative (J : JointReadout k A L n S) (b : Low p) :
    J.model.EquivMod (visit J.model J.first J.second J.third (0 : ZMod P) b)
      (lowChart J (Rebase.low b)) := by
  have h := reduce_clocks J.clocks 0 b (l:=0) (i:=digit (b 0)) (j:=digit (b 1))
    (by simp) (digit_cast _) (digit_cast _)
  simpa only [Int.cast_zero,digit_real,lowChart,Rebase.low] using h

theorem low_distance (J : JointReadout k A L n S) (b b' : Low p) :
    gapAt J b b' = J.model.dist (lowChart J (Rebase.low b)) (lowChart J (Rebase.low b')) :=
  J.model.dist_congr (low_representative J b) (low_representative J b')

theorem low_read (J : JointReadout k A L n S) (i : ι) (b : Low p) :
    J.read i (lowChart J (Rebase.low b)) = S i b 0 :=
  ((J.decoder i).invariant.eq (low_representative J b)).symm.trans (J.exactValue i 0 b)

#print axioms low_filtered
#print axioms low_representative
#print axioms low_distance
#print axioms low_read

end Cyclic.Orders.Joint.Radix
end
