import OrdersUnitsTransCoherent
import OrdersUnitsTransBudget

/-! Nonintegral top primitives on any additive cover. The lifted
orbit, all the prescribed top coefficients, and each coherent cube
change have a common bit budget fixed before the groups are given. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Trans
open Nil Nil.Bin
open Nil.Quant (cap cap_mono)
open scoped Classical
set_option autoImplicit false

theorem orbit (e D k : ℕ) (he : e < D) : Orbit e D k := by
  obtain ⟨c,hc,hcost⟩ := budget e D
  obtain ⟨m,hm,hcoh⟩ := Model.coherent_bound D k
  let a := 1+c
  let b := a*m
  have ha : 1 ≤ a := by unfold a;omega
  have hab : a ≤ b := Nat.le_mul_of_pos_right _ hm
  refine ⟨b+c,by omega,?_⟩
  intro H₀ H _ _ L d hL hd G hs hG Q hQ π hπ r v hr hv g l hg hl hgr hlv hp
  have h : G.step < D := hs.trans_lt he
  obtain ⟨ht,hK,henc,hdec⟩ := hcost hL hd G hs h hG
  obtain ⟨T,hT,hp',htop⟩ := representatives h hG.one Q (hQ.trans hs.symm)
    π hπ r v hr hv g l hg (by rw [hs];exact hl) hgr hlv hp
  have hd' : dim G ≤ L^a := ht.trans (Nat.pow_le_pow_right (by omega) (by unfold a;omega))
  have hc' : (group h).ChartBound ((2:ℝ)^(L^a)) := hK.mono (cap_mono hL (by unfold a;omega))
  have hb' (x : H) : ‖pair h (r x) (T x)‖ ≤ (2:ℝ)^(L^a) :=
    hdec 1 _ (by simpa only [cap,pow_one] using hp' x)
  refine witness_of_bound h (Nat.pow_le_pow_right (by omega) (by omega))
    hd' hc' hT hb' htop ?_
  intro z hz hbound
  obtain ⟨w,hw,_,heq,hf,hb⟩ := hcoh (hL.trans (Nat.le_self_pow (by omega : a ≠ 0) L))
    (group h) rfl hc' hz hbound
  rw [← pow_mul] at hf hb
  exact ⟨w,hw,heq,fun u => henc b _ (hf u),fun u => henc b _ (hb u)⟩

#print axioms orbit
end Cyclic.Orders.Agreement.Trans
end
