import OrdersHaarPull
import OrdersDenomTruncate

/-! A top-invariant readout can use the induction hypothesis directly,
without a loss of dimension or a change in the correlation threshold. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (eps)
set_option autoImplicit false
variable {d k n D : ℕ} {δ : ℝ}

theorem HaarAt.lower (ih : HaarAt (k-1) n D δ) (hk : 1 ≤ k)
    (G : Model d) (h : G.step = k) (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1)
    (ht : ∀ z, G.level G.step z → ∀ x, F (G.leftAction z x) = F x)
    (hb : eps n ≤ ‖G.meanCube k F‖) : G.Capture F D δ := by
  have h' : k-1+1 = k := by omega
  obtain ⟨e,J,hs,π,hπ,_,g,he,hc⟩ := G.truncate_readout (k-1) F
    (by rw [h',← h]; exact ht)
  apply hπ.capture he
  refine ih J hs g ?_ ?_
  · intro y
    obtain ⟨x,rfl⟩ := hπ.onto_induced y
    rw [he]
    exact hf _
  · rw [h',← hc]
    exact hb

#print axioms HaarAt.lower
end Cyclic.Orders.Nil
end
