import OrdersLayersCochainBudget
import OrdersPromoteAlphabet

/-! At the terminal alphabet a zero-radius metric estimate is exact.
The same global bound controls the finite set of corrections and the
single common integral progression. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical
set_option autoImplicit false
variable {k p a b : ℕ} {V : Type} [AddCommGroup V]

namespace Moves

def discrete (V : Type) [AddCommGroup V] : Balls V where
  near _ x := x = 0
  zero _ := rfl
  mono _ h := h
  inv := by intro _ x h; rw [h,neg_zero]
  triangle := by intro _ _ _ _ hx hy; rw [hx,hy,zero_add]

theorem discrete_stable [Module ℚ V] : Short.Lift.Stable (discrete V) := by
  intro r t x hx
  change x = 0 at hx
  change r • x = 0
  rw [hx,smul_zero]

theorem domain_exponent (x : Domain p a b) : p^a • x = 0 := by
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rfl

theorem loss_le {A C : ℕ} (h : A ≤ C) {η : ℝ} (he : 0 ≤ η) :
    (A:ℝ)*η ≤ (C:ℝ)*η := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) he

theorem terminal (k a b : ℕ) (h : CoarseGlobal k) : TerminalAlphabet k a b := by
  obtain ⟨A,hA,repair⟩ := alphabet_repair k
  obtain ⟨G,_,global⟩ := h
  obtain ⟨C,hC,ha,bud⟩ := budget A G 0
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨P,hP⟩ := global (width A n) (width_ge hA hn)
  refine ⟨P,?_⟩
  intro p hp hlarge V _ _ q S η hη hs hS he
  have hl := loss_le ha hη
  obtain ⟨f,hf,hf'⟩ := repair q S hη (hl.trans hs) he
  obtain ⟨D,hd,hin,hsrc⟩ := short_alphabet S hS A
  obtain ⟨T,d,U,hu,ht,hU,hT,hall⟩ := hP (e := a) (t := 0) hlarge
    (domain_exponent (b := b)) (discrete V) discrete_stable D hd f
    (fun c => ⟨_,hin _ (hf' c),sub_self _⟩)
  have hbound := bud (n := n) hn
  refine ⟨f - T,T,d,U,hu.trans hbound.base,
    ht.trans (Nat.pow_le_pow_right (by decide) hbound.base),
    fun i => hbound.transfer hsrc (hU i),fun x => hbound.transfer hsrc (hT x),?_,?_⟩
  · simpa only [Pi.sub_apply,sub_add_cancel] using hf.trans hl
  intro c
  obtain ⟨z,hz,he⟩ := hall c
  have hz' : alt (fun w => (f-T) (slot w c)) = z := sub_eq_zero.mp he
  rw [hz']
  exact hz.mono hbound.base

#print axioms domain_exponent
#print axioms terminal
end Moves
end Cyclic.Orders.Agreement
end
