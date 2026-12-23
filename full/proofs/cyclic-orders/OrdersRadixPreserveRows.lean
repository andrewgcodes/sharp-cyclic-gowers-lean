import OrdersRadixIntegralSum
import OrdersOrderedNearFourAvoid

/-! Choose a common radix from all the integer rows.
Only the threshold for the high modulus depends on the size
of these rows. All four-term identities remain exact. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {B m d : ℕ} {ε : ℝ}
variable {X : Type} [Fintype X] {w : X → Fin d → ℤ} {v : Fin d → Fin m → ℝ}


theorem choose_radix (w : X → Fin d → ℤ) (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ x, 8 * (weight (w x) * (1/(B:ℝ))) ≤ ε := by
  let L := ∑ x, weight (w x)
  have hL : 0 ≤ L := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨B,hB⟩ := exists_nat_gt (8*L/ε)
  have hp : (0:ℝ) < B := (by positivity : 0 ≤ 8*L/ε).trans_lt hB
  refine ⟨B,Nat.cast_pos.mp hp,fun x => ?_⟩
  have hx : weight (w x) ≤ L :=
    single_le_sum (f:=fun y => weight (w y))
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)
  rw [← mul_div_assoc,mul_one,← mul_div_assoc,div_le_iff₀ hp]
  linarith only [hx,(div_lt_iff₀ hε).mp hB]

theorem preserve_rows (q : X → Fin m → ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ P : ℕ, B^(m+1) ≤ P →
      ∃ a : X → ℤ, (∀ x y u t, q x+q y=q u+q t → a x+a y=a u+a t) ∧
        ∀ x (i : Fin m), Approximates (ε/8) ((B:ℝ)^i.val*((a x:ℝ)/P)) (q x i) := by
  obtain ⟨d,w,v,hw,he⟩ := NearFour.GraphLift.integer_model q
  obtain ⟨B,hB,hc⟩ := choose_radix w hε
  refine ⟨B,hB,?_⟩
  intro P hP
  obtain ⟨z,hz⟩ := pack_basis hB hP v
  refine ⟨fun x => pairing z (w x),?_,?_⟩
  · intro x y u t h
    rw [← pairing_add,← pairing_add,he x y u t h]
  intro x i
  rw [hw x]
  obtain ⟨k,hk⟩ := hz (w x) i
  exact ⟨k,hk.trans (by linarith only [hc x])⟩

#print axioms choose_radix
#print axioms preserve_rows

end Cyclic.Orders.Joint.Radix
end
