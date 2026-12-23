import OrdersQuantDecoder
import OrdersNormalizeDefs
import OrdersCoordQuantBudget
import OrdersDenomTower
import OrdersDenomQuant
import OrdersPartnersCard

/-! The number of copies grows linearly in the number of bits
required to control the local inverse. The decoder bound on
the product comes from the small-displacement estimate alone. -/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false

theorem normalize (k : ℕ) : Normalize k := by
  obtain ⟨a,_,hU⟩ := Bin.unit_bound k
  obtain ⟨c,_,hinv⟩ := Bin.inverse_bound k
  obtain ⟨C,hC,h⟩ := normalization_cost k a c
  refine ⟨C,hC,?_⟩
  intro d B hB hd G hk hM
  subst k
  obtain ⟨n,hn⟩ := h hB hd
  let K := ((2*((d:ℝ)+1))^a)^(G.step+2)
  let L := (2*((d:ℝ)+1)*(2:ℝ)^B)^c
  have hK := (hU G rfl).chart.stepBound
  have hL : 1 ≤ L := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) hM.one)
  let b := Bin.representation G
  have hr := b.model.realized b.heights.1 b.heights.2
  obtain ⟨e,J,he,hJ,hJ',ψ,hψ,hp⟩ := tower hr b.hom b.lattice_iff (Bin.dilation G) n
  refine ⟨e,J,?_,hJ.trans b.step,hJ',ψ,hψ,?_⟩
  · rw [he]
    exact (Nat.mul_le_mul_left _ ((Tri.dim_le _).trans
      (Nat.pow_le_pow_left (Bin.index_card G) 2))).trans hn.1
  intro f hf
  have hm := (Bin.expands G).estimate hK b.hom hL (hinv G rfl hM) hM.one hn.2.2 ψ hp hf
  obtain ⟨F,hF,heq⟩ := J.extend_decoder ψ.toFun f (L := 8*K*K*2^G.step)
    (by unfold K; positivity) hf.1 hm
  refine ⟨F,⟨hF.1,?_⟩,heq⟩
  intro x y
  exact (hF.2 x y).trans (mul_le_mul_of_nonneg_right hn.2.1 (J.dist_nonneg x y))

#print axioms normalize
end Cyclic.Orders.Nil
end
