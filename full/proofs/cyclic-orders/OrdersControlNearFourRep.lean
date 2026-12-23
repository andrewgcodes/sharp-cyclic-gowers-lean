import OrdersControlNearFourBasis

/-! Newton expansion intertwines the right-clock action and ordinary
matrix multiplication. The extra coefficients respect the same ideal. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open Period
variable {ι : Type} [DecidableEq ι] {P : Pattern ι} {m n : ℕ}
  {t s : ℝ} {X Y Z : Family ι m}

lemma At.cross_zero (h : At P n t X) (q : Fin m) (u v : Node P)
    (he : P.edge u.1 v.1) (hl : grade P u < grade P v+n) :
    lift P t X q u v = 0 := by
  change coeff (row P t X q u v.1) v.2 = 0
  by_cases h' : P.wt u.1 < P.wt v.1+n
  · unfold row; simp only [h.low q _ _ he h',mul_zero,coeff_zero]
  have hh : uni.deg u.2.val (fun z => bin u.2.val (z+t)) :=
    degree_shift (bin_deg uni uni_id u.2) t
  exact coeff_above (uni.mul hh (h.degree q _ _ he)) (by unfold grade at hl;omega)

lemma At.off (h : At P 1 t X) (q : Fin m) (u v : Node P) (ho : ¬(raised P).edge u v) :
    lift P t X q u v = if u = v then 1 else 0 := by
  by_cases he : P.edge u.1 v.1
  · rw [if_neg (ne_of_apply_ne Sigma.fst (P.ne he))]
    exact h.cross_zero _ _ _ he (Nat.lt_succ_of_le (le_of_not_gt (fun k => ho ⟨.inr he,k⟩)))
  by_cases huv : u.1 = v.1
  · have hw : u.2.val ≤ v.2.val := by
      have hle : grade P u ≤ grade P v := le_of_not_gt fun k => ho ⟨.inl huv,k⟩
      unfold grade at hle
      have := congrArg P.wt huv; omega
    have hiff : u.2.val = v.2.val ↔ u = v :=
      ⟨fun e => node_inj P huv (Fin.ext e),fun e => by rw [e]⟩
    change coeff (row P t X q u v.1) v.2 = _
    have hd (z : ℝ) : X z q u.1 v.1 = 1 := huv ▸ h.diag z q _
    unfold row; simp only [hd,mul_one,coeff_shift_high t _ _ hw,hiff]
  have hd (z : ℝ) : X z q u.1 v.1 = 0 := ((h.valid z).off q _ _ he).trans (if_neg huv)
  rw [if_neg (ne_of_apply_ne Sigma.fst huv)]
  change coeff (row P t X q u v.1) v.2 = _
  unfold row; simp only [hd,mul_zero,coeff_zero]

theorem At.valid_lift (h : At P 1 t X) : (raised P).Valid m (lift P t X) where
  off := h.off
  shared q r u v hm := by
    by_cases he : (raised P).edge u v
    · have hl : ¬ P.mark u.1 v.1 := fun e => hm ⟨e,he.2⟩
      change coeff (row P t X q u v.1) v.2 = coeff (row P t X r u v.1) v.2
      exact congrArg (fun f => coeff f v.2) (funext fun z =>
        congrArg (bin u.2 (z+t) * ·) ((h.valid z).shared q r _ _ hl))
    rw [h.off q _ _ he,h.off r _ _ he]

theorem At.level (h : At P n t X) (q : Fin m) (u v : Node P)
    (he : (raised P).edge u v) (hl : (raised P).wt u - (raised P).wt v < n) :
    lift P t X q u v = 0 := by
  change grade P u - grade P v < n at hl
  obtain ⟨h₀,h₁⟩ := he
  rcases h₀ with he|he
  · change coeff (row P t X q u v.1) v.2 = _
    have hd (z : ℝ) : X z q u.1 v.1 = 1 := he ▸ h.diag z q _
    have ht := h.clock (by omega)
    have hlt : v.2.val < u.2.val := by unfold grade at h₁;have := congrArg P.wt he;omega
    unfold row; simp only [hd,mul_one,ht,add_zero,coeff_bin,if_neg hlt.ne']
  exact h.cross_zero _ _ _ he (by omega)

omit [DecidableEq ι] in
lemma lift_integral (ht : ∃ a : ℤ, t = a) (hx : ∀ z : ℤ, ∀ q i j, ∃ a : ℤ, X z q i j = a)
    (q : Fin m) (u v : Node P) : ∃ a : ℤ, lift P t X q u v = a := by
  obtain ⟨a,rfl⟩ := ht
  apply coeff_int (f := row P a X q u v.1)
  intro j
  obtain ⟨r,hr⟩ := hx j q u.1 v.1
  obtain ⟨s,hs⟩ := bin_int u.2 (j+a)
  push_cast at hr hs
  exact ⟨s*r,by rw [row,hr,hs,Int.cast_mul]⟩

variable [Fintype ι]

theorem At.product (h : At P 1 t X) (e : ∀ z q, Z z q = X (z+s) q * Y z q) :
    lift P (t+s) Z = lift P t X * lift P s Y := by
  funext q
  ext u v
  rw [Pi.mul_apply,Matrix.mul_apply]
  have hr (z) : row P (t+s) Z q u v.1 z =
      ∑ w : Node P, lift P t X q u w * row P s Y q w v.1 z := by
    rw [row,e,Matrix.mul_apply,Finset.mul_sum,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,show z+(t+s) = z+s+t by ring]
    change row P t X q u i (z+s) * Y z q i v.1 = _
    rw [← h.expand,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
  change coeff (row P (t+s) Z q u v.1) v.2 = _
  rw [funext hr,coeff_sum (fun w z => lift P t X q u w * row P s Y q w v.1 z)]
  exact Finset.sum_congr rfl fun _ _ => coeff_mul ..

#print axioms At.product
#print axioms At.valid_lift
#print axioms At.level
end Clock
end Cyclic.Orders.NearFour
end
