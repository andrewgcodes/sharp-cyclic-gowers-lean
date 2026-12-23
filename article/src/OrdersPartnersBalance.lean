import OrdersPartnersBalanceEscape
import OrdersCoordPeriod

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false

variable {d p : ℕ} {G : Model d}

namespace Rarity
open Pair Horizontal

variable (L : Test (H G))

lemma zero_pairing (x : Vec d) : pairing 0 x = 0 := by simp [pairing]

def slope (hs : Strong L) (hne : side L ≠ 0) : Test G where
  k := L.k+1
  pos := Nat.succ_pos _
  le := side_le L hne
  l := side L
  ne := hne
  support := side_support L
  kills := hs

lemma base_lower :
    Cross G.w (L.k-1) (fun x y => pairing (base L) (G.mul x y) -
      (pairing (base L) x + pairing (base L) y)) := by
  by_cases h : base L = 0
  · simp only [h,zero_pairing,add_zero,sub_self]
    exact .zero
  exact (baseTest L h).reduced

lemma side_lower (hs : Strong L) :
    Cross G.w L.k (fun x y => pairing (side L) (G.mul x y) -
      (pairing (side L) x + pairing (side L) y)) := by
  by_cases h : side L = 0
  · simp only [h,zero_pairing,add_zero,sub_self]
    exact .zero
  exact (slope L hs h).reduced

/-- When both labels annihilate the required commutators, the
nonlinear chart terms contribute only lower-degree polynomials. -/
lemma strong_value (hs : Strong L) (g : Cycle G p) (h : ℤ) :
    L.value (g.pair h).path = pairing (base L) (lead L.k g.path) +
      pairing (side L) (lead L.k (fun n => (g.shift h).path n - g.path n)) := by
  have he := encode_lead (raw G) L.l L.k L.pos
    (raw_reduced L (base_lower L) (side_lower L hs)) _ (g.pair h).curve
  simpa only [g.pair_left,g.pair_right] using label_lead L _ he

theorem strong_rare (hs : Strong L) : Rare G (fun g h => L.value (g.pair h).path) := by
  by_cases he : side L = 0
  · have hb := (labels_ne L).resolve_right (not_not.mpr he)
    apply constant (baseTest L hb)
    intro p g h
    rw [strong_value L hs,he,zero_pairing,add_zero]
    rfl
  apply affine (slope L hs he)
  intro p g
  refine ⟨pairing (base L) (lead L.k g.path),fun h => ?_⟩
  rw [strong_value L hs]
  exact congrArg (_ + ·) ((slope L hs he).shift_value g h rfl L.pos)

theorem single : Rare G (fun g h => L.value (g.pair h).path) := by
  by_cases h : Strong L
  · exact strong_rare L h
  exact skew_rare L h

#print axioms strong_value
#print axioms single
end Rarity

/-- A finite family of exclusions on the original cycle makes the
exceptional set of paired shifts arbitrarily small in every step.
There is no primality assumption on the period. -/
theorem pair_rare (S : Finset (Test (Pair.H G))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset (Test G)) (P : ℕ), ∀ (p : ℕ) [NeZero p], P ≤ p →
      ∀ g : Cycle G p, Avoid T g.path →
      (𝔼 h : ZMod p, if Avoid S (g.pair (h.val:ℤ)).path then (0:ℝ) else 1) ≤ ε :=
  Rarity.union (ι := fun g h => g.pair h) Rarity.single S hε

#print axioms pair_rare

end Cyclic.Orders.Nil.Balance
end
