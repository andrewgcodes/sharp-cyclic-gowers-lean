import OrdersRadixTurnClear

/-! The depth sum already bounds the number of rows.
Under the original law, clearing the cuts costs one additional
hundredth after the simultaneous measurement event. -/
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


theorem row_count (H : Fin r → Table p n) :
    Fintype.card (Row H) ≤ ∑ i, ∑ j, ((H i).depth j + 1) := by
  let e : Row H → RowDigits H := fun j => ⟨j,⟨0,Nat.succ_pos _⟩⟩
  have he : Function.Injective e := fun _ _ h => congrArg Sigma.fst h
  exact (Fintype.card_le_of_injective e he).trans_eq (row_digit_count H)

lemma margin_small (U : ℕ) (hn : 1 ≤ n) : eps ((U+11)*n) ≤ 1/4 := by
  have hb : 2 ≤ (U+11)*n := by
    have := Nat.le_mul_of_pos_right (U+11) hn
    omega
  exact (Sharp.Select.eps_mono hb).trans (by norm_num [eps])

theorem clear_rows [NeZero p] (μ : Law (Point (ZMod p))) (S : Point (ZMod p) → Prop)
    (hs : 99/100 ≤ μ.probability S) (hn : 1 ≤ n)
    (hw : (∑ i, ∑ j, ((H i).depth j + 1)) ≤ U*n^2)
    (f : Point (ZMod p) → Row H → ℝ) :
    ∃ a : ℝ, |a| ≤ 1 ∧ ∃ T : Point (ZMod p) → Prop,
      98/100 ≤ μ.probability T ∧ (∀ x, T x → S x) ∧
        ∀ x, T x → ∀ j, ClearAt a (f x j) (eps ((U+11)*n)) := by
  obtain ⟨a,ha,T,ht,hi,hc⟩ := restrict_clear μ S f hn ((row_count H).trans hw)
  exact ⟨a,ha,T,by linarith,hi,hc⟩

#print axioms row_count
#print axioms margin_small
#print axioms clear_rows

end Cyclic.Orders.Joint.Radix
end
