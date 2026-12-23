import OrdersReturnMetricPair
import OrdersOrderedMetricReadout

/-! Apply one common ordered tag difference before eliminating the
palette term. Restore the original identity by one pure split error.
The network's output radius and box do not need to be enlarged. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Coefficients Ordered Short Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {H U V : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  {n m r t L d e j : ℕ}

lemma cut_map (a : Cut.Split H m r n) (M : U →ₗ[ℚ] V) (F : Tab m r H U) :
    Cut.applyTo a (fun p x z => M (F p x z)) = fun p x z => M (Cut.applyTo a F p x z) :=
  (Cut.apply_map a M (fun _ _ => map_sub M _ _) F).symm

omit [Module ℚ V] in
lemma cut_add (a : Cut.Split H m r n) (F G : Tab m r H V) :
    Cut.applyTo a (F+G) = Cut.applyTo a F + Cut.applyTo a G := by
  have h := Cut.apply_sub a (F+G) G
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

lemma cut_eq (a : Cut.Split H m r n)
    (M₁ M₂ M₃ : (Fin d → ℚ) →ₗ[ℚ] V) (N : (Fin e → ℚ) →ₗ[ℚ] V)
    (X Y Z : Tab m r H (Fin d → ℚ)) (T : Tab m r H (Fin e → ℚ)) :
    Cut.applyTo a (fun p x z =>
      M₁ (X p x z) + M₂ (Y p x z) - M₃ (Z p x z) - N (T p x z)) =
    fun p x z => M₁ (Cut.applyTo a X p x z) + M₂ (Cut.applyTo a Y p x z) -
      M₃ (Cut.applyTo a Z p x z) - N (Cut.applyTo a T p x z) := by
  change Cut.applyTo a (((fun p x z => M₁ (X p x z)) + (fun p x z => M₂ (Y p x z)) -
    (fun p x z => M₃ (Z p x z))) - (fun p x z => N (T p x z))) = _
  rw [Cut.apply_sub,Cut.apply_sub,cut_add,cut_map,cut_map,cut_map,cut_map]
  rfl

omit [Module ℚ V] in
lemma cut_prepare [Nonempty H] {B : Balls V} {P : Fin j → V} {F : Tab m r H V}
    (h : Err m r n (Thick B t (RBox L P)) F) :
    ∃ a : Cut.Split H m r n, ∀ p x z,
      Thick B (diffCost m r*t) (RBox (diffCost m r*(L+1)) P) (Cut.applyTo a F p x z) := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨a,ha⟩ := Cut.kill hg
  have h' := Cut.near a (C := combined B t L P) (F := F-g)
    (fun p x z => to_combined (he p x z))
  rw [Cut.apply_sub,ha,sub_zero,mul_one] at h'
  refine ⟨a,fun p x z => ?_⟩
  rw [Nat.mul_comm (diffCost m r) (L+1)]
  exact from_combined (h' p x z)

lemma cut_restore (a : Cut.Split H m r n) (M₁ : (Fin d → ℚ) →ₗ[ℚ] V)
    (M : (Fin e → ℚ) →ₗ[ℚ] V) (X : Tab m r H (Fin d → ℚ)) (T : Tab m r H (Fin e → ℚ))
    (Q : V → Prop)
    (h : ∀ p x z, Q (M₁ (Cut.applyTo a X p x z) - M (Cut.applyTo a T p x z))) :
    Err m r (diffCost m r*n) Q (fun p x z => M₁ (X p x z) - M (T p x z)) := by
  let F : Tab m r H V := (fun p x z => M₁ (X p x z)) - fun p x z => M (T p x z)
  refine ⟨_,Cut.discard' a F,fun p x z => ?_⟩
  change Q (F p x z - (F p x z - Cut.applyTo a F p x z))
  rw [sub_sub_cancel]
  unfold F
  rw [Cut.apply_sub,cut_map,cut_map]
  exact h p x z

def asRows (X : Tab m r H U) (a : (Fin m → H) × H × (Fin r → H)) := X a.1 a.2.1 a.2.2

lemma pair_bounds (m r c : ℕ) : ∃ C : ℕ, diffCost m r ≤ C ∧ ∀ L, 2 ≤ L →
    (diffCost m r*(L+1))^c * diffCost m r ≤ L^C := by
  have h : Growth (fun L => (diffCost m r*(L+1))^c * diffCost m r) :=
    (((Growth.const _).mul (Growth.base.add (Growth.const 1))).pow c).mul (Growth.const _)
  obtain ⟨b,hb⟩ := h
  exact ⟨diffCost m r + b,Nat.le_add_right _ _,fun L hL =>
    (hb L hL).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))⟩

theorem pair (m r : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ PairAt m r C := by
  obtain ⟨c,_,hc⟩ := one_pair
  obtain ⟨C,hC,hcap⟩ := pair_bounds m r c
  have hpos : 1 ≤ diffCost m r := Nat.one_le_pow _ _ (by decide)
  refine ⟨C,hpos.trans hC,?_⟩
  intro n L d e j k t u K hn hL hd he H V _ _ _ B hB A P W M₁ M₂ M₃ N hm
    X Y Z T hx hy hz ht h hg
  let l := diffCost m r*(L+1)
  have hl : L ≤ l := (Nat.le_succ L).trans (Nat.le_mul_of_pos_left _ hpos)
  have h₁ : l^c*diffCost m r ≤ L^C := hcap L (hn.trans hL)
  have h₂ : l^c ≤ L^C := (Nat.le_mul_of_pos_right _ hpos).trans h₁
  have h₃ : l^c*(diffCost m r*t) ≤ L^C*t := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ h₁
  have hg' : Good B (l^c*(diffCost m r*t)) (l^c) P u K W M₁ M₂ M₃ := by
    intro a b c ha hb hc he
    exact hg _ _ _ (ha.bits_mono h₂) (hb.bits_mono h₂) (hc.bits_mono h₂)
      (he.mono h₃ (fun _ h => h.mono h₂))
  obtain ⟨a,ha⟩ := cut_prepare h
  rw [cut_eq] at ha
  obtain ⟨M,hM,hout⟩ := hc ((hn.trans hL).trans hl) (hd.trans hl) (he.trans hl)
    B hB A P W M₁ M₂ M₃ N (hm.mono hl)
    (asRows (Cut.applyTo a X)) (asRows (Cut.applyTo a Y)) (asRows (Cut.applyTo a Z))
    (asRows (Cut.applyTo a T))
    (fun _ => Cut.small a hx _ _ _) (fun _ => Cut.small a hy _ _ _)
    (fun _ => Cut.small a hz _ _ _) (fun _ => Cut.small a ht _ _ _) (fun _ => ha _ _ _) hg'
  refine ⟨M,hM.mono h₂,?_⟩
  exact (cut_restore a M₁ M X T _ (fun p x z => hout (p,x,z))).mono
    (Nat.mul_le_mul_right n hC) (fun _ => id)

#print axioms pair
end Cyclic.Orders.Return.Metric
end
