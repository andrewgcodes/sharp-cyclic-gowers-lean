import OrdersCrossingBand

/-! Count offsets using canonical representatives. Including
zero gives the stated bound even for a short interval. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable {T : ℕ}


lemma band_count [NeZero T] :
    p ≤ 16*T*(univ.filter (band T : ZMod p → Prop)).card := by
  let S := univ.filter (band T : ZMod p → Prop)
  have ht : 1 < 16*T := by have := NeZero.pos T; omega
  have hlt : p / (16*T) < p := Nat.div_lt_self (NeZero.pos p) ht
  have hs : range (p/(16*T)+1) ⊆ S.image ZMod.val := by
    intro a ha
    have hq : a ≤ p/(16*T) := Nat.le_of_lt_succ (mem_range.mp ha)
    have hval := ZMod.val_natCast_of_lt (hq.trans_lt hlt)
    refine mem_image.mpr ⟨(a:ZMod p),mem_filter.mpr ⟨mem_univ _,?_⟩,hval⟩
    rw [band,hval]
    exact (Nat.mul_le_mul_left _ hq).trans (Nat.mul_div_le _ _)
  have hc := (card_le_card hs).trans card_image_le
  rw [card_range] at hc
  apply le_trans _ (Nat.mul_le_mul_left (16*T) hc)
  have h := Nat.mod_add_div p (16*T)
  have hm := Nat.mod_lt p (show 0 < 16*T by omega)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem band_mass [NeZero T] :
    1/(16*(T:ℝ)) ≤ 𝔼 q : ZMod p, if band T q then (1:ℝ) else 0 := by
  have ht : (0:ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (16*(T:ℝ))]
  exact_mod_cast (band_count (p:=p) (T:=T))

#print axioms band_count
#print axioms band_mass

end Cyclic.Orders.Joint.Crossing
end
