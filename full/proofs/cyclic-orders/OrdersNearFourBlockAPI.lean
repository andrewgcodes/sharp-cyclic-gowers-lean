import OrdersNearFourBlockDefs

noncomputable section
namespace Cyclic.Orders.NearFour
open scoped ComplexConjugate
set_option autoImplicit false
variable {p D E n m b t C A : ℕ} [NeZero p] {g : ZMod p → ℂ}

theorem Block.mono (h : Block D n g) (hd : D ≤ E) (hb : n ≤ m) : Block E m g := by
  intro N _ u q
  obtain ⟨d,hle,G,hs,hr,a,ha,hi,hl⟩ := h u q
  refine ⟨d,hle.trans hd,G,hs,hr,a,ha,hi,fun x y => ?_⟩
  have ht := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb) (G.dist_nonneg (G.orbit a x) (G.orbit a y))
  exact ⟨(hl x y).1.trans ht,(hl x y).2.trans ht⟩

theorem Block.conj (h : Block D n g) : Block D n (fun x => conj (g x)) := by
  intro N _ u q
  obtain ⟨d,hle,G,hs,hr,a,ha,hi,hl⟩ := h u q
  refine ⟨d,hle,G,hs,hr,a,ha,hi,fun x y => ⟨(hl x y).1,?_⟩⟩
  rw [← map_sub,Complex.norm_conj]
  exact (hl x y).2

theorem Track.mono (h : Track b t C g) (hc : C ≤ A) : Track b t A g :=
  Block.mono h (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_right _ hc)

theorem Track.conj (h : Track b t C g) : Track b t C (fun x => conj (g x)) :=
  Block.conj h

#print axioms Block.mono
#print axioms Block.conj
end Cyclic.Orders.NearFour
end
