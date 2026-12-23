import OrdersControlQuantSuspend
import OrdersControlQuantDefs
import OrdersDescentLift

/-! Exact translated test on a complete block of representatives.
Both the chart and decoder estimates depend polynomially on the
input bit bound. The group orbit has least period N. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period
set_option autoImplicit false

theorem quant_pull_block (k : ℕ) (hk : 1 ≤ k) : Quant.Block k := by
  obtain ⟨C,hC,h⟩ := quant_suspend k hk
  refine ⟨C,hC,?_⟩
  intro d B hB hd G hs hG
  obtain ⟨hD,hstep,hchart,hpull⟩ := h hB hd G hs hG
  refine ⟨hD,hstep,hchart,?_⟩
  intro N p _ _ u hu F hF t m
  obtain ⟨g,F',hg,_,hmin,hF',he⟩ := hpull hu hF (by positivity) le_rfl
    Control.Period.circle_cut (one_le_pow₀ (by norm_num)) t (N*m.val)
  refine ⟨g,F',hg,hmin,hF',fun x => ?_⟩
  have hlt : (x-t).val + N*m.val < p := by
    have hs := Nat.mul_le_mul_left N m.isLt
    rw [Nat.mul_succ] at hs
    have := Gowers.copies_upper N p
    have := (x-t).val_lt
    omega
  rw [he,Gowers.pullTest,Gowers.atBlock,ZMod.val_natCast_of_lt hlt,Nat.cast_add]
  rfl

theorem quant_pull_poly (k : ℕ) (hk : 1 ≤ k) : Quant.Poly k := by
  obtain ⟨C,hC,h⟩ := quant_pull_block k hk
  refine ⟨C,hC,?_⟩
  intro d B hB hd G hs hG
  obtain ⟨hD,hstep,hchart,hpull⟩ := h hB hd G hs hG
  refine ⟨hD,hstep,hchart,?_⟩
  intro N p _ _ u hu F hF t m
  obtain ⟨w,hw,he⟩ := hu.lift_zmod
  obtain ⟨g,F',hg,hmin,hF',ht⟩ := hpull hw hF t m
  have hh (y : ZMod p) : F (w y.val) = F (u y) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hF.eq (he y.val)
  exact ⟨g,F',hg,hmin,hF',fun x => by rw [ht,funext hh]⟩

#print axioms quant_pull_block
#print axioms quant_pull_poly
end Cyclic.Orders.Nil.Period
