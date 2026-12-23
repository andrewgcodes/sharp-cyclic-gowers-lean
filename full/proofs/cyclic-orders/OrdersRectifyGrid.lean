import OrdersRectifyWords

/-! Period wraps and the residue diameter give a single
multiplier before extracting any coordinate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
open NearFour (Vec Formal)
open NearFour.ShortGrid (combine Coeff Useful graph)
variable {p r n B K : ℕ} [NeZero p] {I : Type} {d J : Fin r → ℕ}
    {χ : Fin r → ZMod p} {β : Fin r → Vec r} {a : Fin r → ZMod p}
    {Y : ZMod p → Vec r} {S : Finset (ZMod p)} {tag : ZMod p → I}

def width (B r K : ℕ) := 2*B+r*(B*1*K+2*B)

theorem scaled
    (hd : ∀ i, 1 ≤ d i)
    (hS : Fintype.card (ZMod p) ≤ B * S.card)
    (he : Useful n χ Y (restrict S tag) S)
    (hβ : ∀ i, (a i,β i) ∈ graph χ)
    (hJ : ∀ i, 1 ≤ J i) (hK : ∀ i, d i ≤ K * J i)
    (hn : (∑ i, ((B*J i:ℕ):ℝ) * ‖β i‖) ≤ Sharp.eps n)
    (f : ZMod p → Coeff r)
    (hr : ∀ w : Formal (ZMod p), ∀ z, w.eval Y = combine β z → w.eval f = z)
    (g : Coeff r →+ G)
    (hR : 0 ≤ R) (h : Long π L) (hL : 3*(width B r K*R) ≤ L)
    (hs : ∀ x ∈ S, ∀ y ∈ S, tag x = tag y → Close π R (g (f x)-g (f y))) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ ∀ i, Close π (width B r K*R / d i)
      (q • g (Pi.single i 1)) := by
  obtain ⟨q,hq,hq',H⟩ := NearFour.ShortGrid.simultaneous hS he hβ hJ hK hn
  refine ⟨q,hq,hq',fun i => division h hL _ (hd i) ?_⟩
  intro j hj
  let z := j • (Pi.single i 1 : Coeff r)
  have hz (k : Fin r) : |z k| ≤ (↑(1:ℕ):ℤ) * d k := by
    by_cases hk : k=i
    · subst k
      simpa [z] using hj
    simp [z,hk]
  obtain ⟨w,hw,hl,hw'⟩ := (H 1 z hz).witness
  have h₁ := hr w (q • z) (by rwa [map_nsmul])
  have h₂ := read_word (f:=fun t => g (f t)) hR hs w hw
  have h₃ : w.eval (fun t => g (f t)) = g (w.eval f) := by
    simp only [Formal.eval,map_sum,map_zsmul,map_sub]
  rw [h₃,h₁,map_nsmul,show g z = j • g (Pi.single i 1) from map_nsmul ..,
    smul_comm q j] at h₂
  exact h₂.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hR)

#print axioms scaled
end Cyclic.Orders.Joint.Rectify
end
