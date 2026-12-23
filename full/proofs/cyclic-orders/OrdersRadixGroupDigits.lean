import OrdersRadixVariableWidth

/-! Expand the physical directions once in an arbitrary abelian group.
Every offset in the original box is then an offset in the new one,
using the same signed digits across all projections. -/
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
open ArrayLift (digitLine)
variable {I G : Type} [Fintype I] [AddCommGroup G] {J K L : ℕ} {b : I → ℕ}


def wideOffset (s : G) (w : I → G) (z : I → ℤ) := s + ∑ i, z i • w i

def placeVector (n : ℕ) (b : I → ℕ) (w : I → G) (a : Places n b) :=
  ((2:ℤ)^n)^a.2.val • w a.1

def placeDigit (n : ℕ) (b : I → ℕ) (z : I → ℤ) (a : Places n b) :=
  signed (2^n) a.2.val (z a.1)

omit [Fintype I] in
lemma place_bound (n : ℕ) (b : I → ℕ) (z : I → ℤ) (a : Places n b) :
    |(placeDigit n b z a : ℝ)| ≤ (2:ℝ)^n := by
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  exact_mod_cast (signed_bound (show 0 < 2^n by positivity) a.2.val (z a.1))

theorem place_value (hn : 1 ≤ n) (w : I → G) {z : I → ℤ}
    (hz : ∀ i, (z i).natAbs ≤ 2^(b i)) :
    (∑ a : Places n b, placeDigit n b z a • placeVector n b w a) = ∑ i, z i • w i := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => signed_action hn (hz i) (w i)

theorem place_box (hn : 1 ≤ n) (hi : Fintype.card I ≤ J*n)
    (hb : ∑ i, b i ≤ U*n^2) (w : I → G) :
    ∃ m ≤ (U+J)*n, ∃ c : Fin m → G, ∀ z : I → ℤ, (∀ i, (z i).natAbs ≤ 2^(b i)) →
      ∃ d : Fin m → ℤ, (∀ j, |(d j:ℝ)| ≤ (2:ℝ)^n) ∧
        ∀ s : G, digitLine s c d = wideOffset s w z := by
  let e := (Fintype.equivFin (Places n b)).symm
  refine ⟨_,place_count hn hi hb,placeVector n b w ∘ e,?_⟩
  intro z hz
  refine ⟨placeDigit n b z ∘ e,fun j => place_bound n b z (e j),?_⟩
  intro s
  unfold digitLine wideOffset
  exact congrArg (s + ·) ((e.sum_comp
    (fun a => placeDigit n b z a • placeVector n b w a)).trans (place_value hn w hz))

#print axioms place_bound
#print axioms place_value
#print axioms place_box

end Cyclic.Orders.Joint.Radix
end
