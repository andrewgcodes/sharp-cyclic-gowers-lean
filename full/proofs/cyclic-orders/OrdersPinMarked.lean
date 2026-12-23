import OrdersPinReport

noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

open Gowers
open Cyclic.Orders.Flag (avg X der)
variable {G : Type} [AddCommGroup G] {p r : ℕ} [NeZero p]

theorem selected_gain (S : Finset (ZMod p)) (x : ZMod p → G) (V : ZMod p → ℂ)
    (f : ZMod p → ℂ) (h : X p r) (ξ : ZMod p) {δ β : ℝ}
    (hm : δ ≤ ‖hat (der f h) ξ‖^2)
    (hβ : 0 ≤ β) (hs : β ≤ score (fun a : S => x a) p 4 (site S V ξ)) :
    δ * β ≤ (𝔼 a, 𝔼 b, avg f (Fin.cons (a-b) h : X p (r+1)) * coeffTest S x 4 V a b).re := by
  rw [weighted_identity]
  exact (mul_le_mul hm hs hβ (sq_nonneg _)).trans (single_le_sum
    (f:=fun j => ‖hat (der f h) j‖^2 * score (fun s : S => x s) p 4 (site S V j))
    (fun j _ => mul_nonneg (sq_nonneg _) (score_nonneg _ (Nat.cast_pos.mpr (NeZero.pos p)) _ _)) (mem_univ ξ))

def Chain (S : Finset (ZMod p)) (x : ZMod p → G) (V : ZMod p → ℂ)
    (ξ : ZMod p) (D κ ε : ℝ) :=
  let z := fun a : S => x a
  Function.Injective z ∧ (letters z).card ≤ D*p ∧
    ∃ (T : Type) (F : T → S → ℂ) (s t : T),
      Degrees.five (adjacent z p κ ε F) s t ∧ ratio (F t) (F s) = site S V ξ

theorem Chain.gain {S : Finset (ZMod p)} {x : ZMod p → G} {V : ZMod p → ℂ}
    {ξ : ZMod p} {D κ ε : ℝ} (h : Chain S x V ξ D κ ε) (hD : 0 < D)
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) :
    κ^10 / D^4 - 4*ε ≤ score (fun a : S => x a) p 4 (site S V ξ) := by
  obtain ⟨hx,hd,T,F,s,t,hw,he⟩ := h
  have hc : (Fintype.card S:ℝ) ≤ p := by
    rw [Fintype.card_coe]
    exact_mod_cast (card_le_univ S).trans_eq (ZMod.card p)
  rw [← he]
  exact five_gain hx (Nat.cast_pos.mpr (NeZero.pos p)) hD hc hd hε hκ hw

end Cyclic.Orders.Joint.Pin
end
