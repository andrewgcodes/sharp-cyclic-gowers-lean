import OrdersNetworkNearFourAnchorFamily

/-! One axis family and one surviving event work simultaneously for
all labels, all the test positions and all bounded multiples. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {I J : Type} {p r l j a b q n : ℕ} [NeZero p] {Y : ZMod p → Vec r}

theorem anchor_bridge (h : Anchors) : AnchorBridge := by
  intro A ha
  obtain ⟨B,_,hB⟩ := h A ha
  let C := 2*B + 5*A + 4
  refine ⟨C,by unfold C; omega,?_⟩
  intro n hn p r l j _ Y hy _hl hj G S hS hs Ω I J _ _ E hE f g hf hsplit
  have hb (x i) : (G.T x i).natAbs ≤ 2^(A*n) := by
    have h₀ := G.bound x i
    rw [Int.abs_eq_natAbs] at h₀
    apply le_trans _ (PairProof.power_mono hj)
    exact_mod_cast h₀
  obtain ⟨s,D,t,z,w,hr,hD,hd,ht,hz,hreg,hw,he⟩ :=
    hB n hn hy.size G.T hb (PairProof.reg_mono G.regular hj) S hS hs
  let data : AnchorRead.Data G (B*n) S :=
    ⟨s,D,t,z,w,hr,hD,hd,ht,hz,hreg,hw,he⟩
  obtain ⟨q,E',hp,hq,he',hpr,hgen⟩ := AnchorRead.freeze G E hE f hf
  have hsize : 2*(B*n)+A*n+4*j+4 ≤ C*n := by
    unfold C
    rw [add_mul,add_mul,mul_assoc,mul_assoc 5]
    omega
  obtain ⟨F,htest⟩ := data.family hy hp (hq.trans (PairProof.power_mono
    (by omega : 3*j ≤ 4*j))) hsize
  exact ⟨F,E',he',(eps_le (by omega : A*n + 3*j ≤ C*n)).trans hpr,
    fun i x hx => htest (hgen i x hx) (hsplit i x (he' x hx))⟩

#print axioms anchor_bridge

end Cyclic.Orders.NearFour
end
