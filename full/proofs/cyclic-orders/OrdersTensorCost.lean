import OrdersTensorRead

/-! Charge exactly one product of ordinary and pair
widths. In the coarse block every single-slot factor is an
integer on actual inputs, including the constant. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
variable {S} [NeZero p] (h : S.Bounded D n r q a)
include h


lemma Sheet.Bounded.width_le : S.width ≤ 3*(1+3*n)*r := by
  have hd := h.lifted.size
  simp only [Sheet.width,Sheet.Positions,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_prod,Fintype.card_fin]
  rw [← sum_add_distrib]
  have hb (i : Fin 3) :
      (1+S.d+S.d)*S.oldWidth i + S.d*S.newWidth i ≤ (1+3*n)*r := by
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (h.oldRank i))
      (Nat.mul_le_mul_left _ (h.newRank i))).trans
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  apply (sum_le_sum (s:=univ) (fun i _ => hb i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

lemma Sheet.Bounded.coarse_slot (x : ZMod p) :
    integral (S.coarseSlot x) ∧ ∀ j, |S.coarseSlot x j| ≤ 2^n := by
  have h₀ (j : Fin (1+S.d+S.d)) : ∃ k : ℤ, S.coarseSlot x j = k ∧ |(k:ℝ)| ≤ 2^n := by
    unfold Sheet.coarseSlot
    rw [← h.coarse_linear]
    cases j using Fin.addCases with
    | left j =>
      cases j using Fin.addCases with
      | left i =>
        refine ⟨1,by simp [collect],?_⟩
        simpa using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n))
      | right i => exact ⟨0,by simp [collect],by simp⟩
    | right j =>
      refine ⟨S.coarse x j,?_,?_⟩
      · rw [collect,Fin.append_right]
        rfl
      exact_mod_cast h.coarse_size x j
  constructor
  · intro j
    obtain ⟨k,hk,_⟩ := h₀ j
    exact ⟨k,hk⟩
  intro j
  obtain ⟨k,hk,hs⟩ := h₀ j
  rwa [hk]

#print axioms Sheet.Bounded.width_le
#print axioms Sheet.Bounded.coarse_slot

end Cyclic.Orders.Joint.Response
end
