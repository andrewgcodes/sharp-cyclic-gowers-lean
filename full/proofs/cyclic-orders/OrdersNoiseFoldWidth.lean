import OrdersNoiseTestSums
import OrdersPartnersExactFourBox

/-! A translation of an evaluated code can be
recorded on a larger code space. The input-to-output information
is bounded by the change in the code alphabet, without assuming
that evaluation is injective. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}
variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}
open Cyclic.Orders.NearFour.Exact.Fresh (Digit Raw intVec intVec_bound intVec_inj intVec_surj card_raw ev_add)
variable {d e r R h t : ℕ}

section
variable {α β : Type} [Fintype α] [Fintype β] [Nonempty α]

theorem channel (f : α → G) (g : β → G) (update : G → α → β)
    (hi : ∀ x, Function.Injective (update x))
    (he : ∀ x, 0 < X.mass x → ∀ a, g (update x a) = f a+x) :
    ((Law.unif α).map f).cost X ≤ Real.log (Fintype.card β) - Real.log (Fintype.card α) := by
  let U := Law.unif α
  let K := fun x => U.map (update x)
  let Y := U.map f
  have h (x) (hx : 0 < X.mass x) : (K x).map g = Y.map (fun y => y+x) := by
    rw [show K x = U.map (update x) by rfl,Law.map_map,show Y = U.map f by rfl,Law.map_map]
    exact congrArg U.map (funext fun a => he x hx a)
  have hB : X.bind (fun x => (K x).map g) = Y.conv X := by
    apply Law.avg_ext
    intro u
    rw [Law.avg_bind,Law.avg_conv,Law.avg_swap]
    apply Law.avg_congr
    intro x hx
    rw [h x hx,Law.avg_map]
  have hl : X.IC (fun x => (K x).map g) = Y.cost X := by
    rw [Law.IC,Law.cost,hB]
    congr 1
    rw [← X.avg_const Y.H]
    apply X.avg_congr
    intro x hx
    exact
      (congrArg Law.H (h x hx)).trans (Law.H_map_inj Y _ (add_left_injective _))
  change Y.cost X ≤ _
  rw [← hl]
  apply (X.IC_postcomp K g).trans
  have hh (x) : (K x).H = Real.log (Fintype.card α) :=
    (Law.H_map_inj U _ (hi x)).trans (Law.unif_H _)
  rw [Law.IC]
  simp only [hh,Law.avg_const]
  exact sub_le_sub (X.bind K).H_card le_rfl

#print axioms channel
end

/-! The information price of enlarging the two
integer boxes is additive in the dimensions. Separate radii
allow the first dimension to have no prescribed upper bound. -/
section
abbrev Code (d e T R : ℕ) := Raw d T × Raw e R

lemma log_code (d e T R : ℕ) :
    Real.log (Fintype.card (Code d e T R)) =
      d*Real.log (2*T+1) + e*Real.log (2*R+1) := by
  rw [Fintype.card_prod,card_raw,card_raw,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow]
  push_cast
  rfl

lemma increase (d T h : ℕ) :
    d*Real.log (2*((T+h:ℕ):ℝ)+1) - d*Real.log (2*T+1) ≤
      (d:ℝ)*(2*h)/(2*T+1) := by
  push_cast
  rw [← mul_sub,← Real.log_div (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
    (by positivity : 0 ≤ (d:ℝ))).trans
  exact le_of_eq (by field_simp;ring)

lemma code_price (d e T R h t : ℕ) :
    Real.log (Fintype.card (Code d e (T+h) (R+t))) -
    Real.log (Fintype.card (Code d e T R)) ≤
      (d:ℝ)*(2*h)/(2*T+1) + e*(2*t)/(2*R+1) := by
  rw [log_code,log_code,add_sub_add_comm]
  exact add_le_add (increase ..) (increase ..)

#print axioms code_price
end

end Cyclic.Orders.Joint.Smoothed
end
