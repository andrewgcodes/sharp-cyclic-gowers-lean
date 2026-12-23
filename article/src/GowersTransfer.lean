import GowersCutoff
import GowersFourier
import Mathlib.Data.Nat.Prime.Infinite

/-!
Extraction of a full block with no loss from a partial block. The transfer
theorem leaves the family of tests arbitrary, separating this finite argument
from the geometric construction that represents a translated cutoff test.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

variable {N p L : ℕ} [NeZero N] [NeZero p]

def corr (f g : H → ℂ) : ℝ := ‖𝔼 x, f x * g x‖

def atBlock (N : ℕ) (m : ℕ) (g : ZMod p → ℂ) (x : ZMod N) : ℂ :=
  g ↑(x.val + N*m)

def pullTest (t : ZMod N) (m : ℕ) (g : ZMod p → ℂ) (x : ZMod N) : ℂ :=
  ↑(cutoff (x-t)) * atBlock N m g (x-t)

omit [NeZero p] in
theorem pullTest_corr (t : ZMod N) (m : ℕ) (f : ZMod N → ℂ) (g : ZMod p → ℂ) :
    corr f (pullTest t m g) = corr (localize f t) (atBlock N m g) := by
  unfold corr
  rw [← expect_translate t (fun x => f x * pullTest t m g x)]
  congr 1
  refine expect_congr rfl fun x _ => ?_
  rw [pullTest, add_sub_cancel_left, localize]
  ring

omit [NeZero p] [NeZero N] in
theorem pullTest_bound {g : ZMod p → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (t x : ZMod N) (m : ℕ) :
    ‖pullTest t m g x‖ ≤ 1 := by
  rw [pullTest, norm_mul, Complex.norm_real, cutoff, Real.norm_of_nonneg (circleCut_nonneg _)]
  exact mul_le_one₀ (circleCut_le _) (norm_nonneg _) (hg _)

theorem block_sum (hp : N*L ≤ p) (f : ZMod N → ℂ) (g : ZMod p → ℂ) :
    (∑ x, repeatBlocks p L f x * g x) =
      ∑ m : Fin L, (N:ℂ) * 𝔼 x, f x * atBlock N m.val g x := by
  let a := fun r : Fin L × ZMod N => (↑(r.2.val + N*r.1.val) : ZMod p)
  have ha (r : Fin L × ZMod N) : r.2.val + N*r.1.val < N*L := by
    have ht := Nat.mul_le_mul_left N r.1.isLt
    rw [Nat.mul_succ] at ht
    have hn := r.2.val_lt
    omega
  have hv (r : Fin L × ZMod N) : (a r).val = r.2.val + N*r.1.val :=
    ZMod.val_natCast_of_lt ((ha r).trans_le hp)
  have hm (r : Fin L × ZMod N) : ((a r).val : ZMod N) = r.2 := by
    rw [hv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  have hd (r : Fin L × ZMod N) : (a r).val / N = r.1.val := by
    rw [hv, Nat.add_mul_div_left _ _ (NeZero.pos N), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]
  have he : (∑ x, repeatBlocks p L f x * g x) =
      ∑ x : ZMod p with x.val < N*L, repeatBlocks p L f x * g x := by
    symm
    exact sum_filter_of_ne fun x _ hx => by
      by_contra hn
      exact hx (by simp [repeatBlocks, hn])
  have hor (m : Fin L) : (N:ℂ) * (𝔼 x, f x * atBlock N m.val g x) =
      ∑ x, f x * atBlock N m.val g x := by
    simpa only [ZMod.card] using Fintype.card_mul_expect (fun x => f x * atBlock N m.val g x)
  rw [he]
  simp only [hor]
  rw [← Fintype.sum_prod_type (fun r : Fin L × ZMod N => f r.2 * atBlock N r.1.val g r.2)]
  symm
  refine sum_nbij a ?_ ?_ ?_ ?_
  · intro r _
    exact mem_filter.mpr ⟨mem_univ _, by rw [hv]; exact ha r⟩
  · intro r _ s _ hrs
    exact Prod.ext (Fin.ext (by rw [← hd r, ← hd s, hrs])) (by rw [← hm r, ← hm s, hrs])
  · intro x hx
    have hxl := (mem_filter.mp hx).2
    have hx' : x.val / N < L := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
      (by rw [Nat.mul_comm]; exact hxl)
    refine ⟨(⟨_,hx'⟩, ↑x.val), mem_univ _, ?_⟩
    apply ZMod.val_injective p
    rw [hv, ZMod.val_natCast]
    exact Nat.mod_add_div _ _
  · intro r _
    have hl : (a r).val < N*L := by rw [hv]; exact ha r
    rw [repeatBlocks, if_pos hl, hm]
    rfl

theorem block_extract (hp : N*L ≤ p) (hl : 0 < L) (f : ZMod N → ℂ) (g : ZMod p → ℂ) :
    ∃ m : Fin L, corr (repeatBlocks p L f) g ≤ corr f (atBlock N m.val g) := by
  let _ : NeZero L := ⟨hl.ne'⟩
  obtain ⟨m,_,hm⟩ := exists_max_image univ
    (fun m : Fin L => corr f (atBlock N m.val g)) univ_nonempty
  refine ⟨m, ?_⟩
  unfold corr
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, block_sum hp, norm_div, Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul, Complex.norm_natCast]
  apply le_trans (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (Nat.cast_nonneg N)))
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  have he : (N:ℝ)*L ≤ p := by exact_mod_cast hp
  calc
    _ = corr f (atBlock N m.val g) * ((N:ℝ)*L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem padding_extract (hp : 8*N ≤ p) (f : ZMod N → ℂ) (g : ZMod p → ℂ) :
    ∃ m : Fin (copies N p), corr (padding p f) g ≤ corr f (atBlock N m.val g) := by
  have hn := NeZero.pos N
  exact block_extract (L := copies N p) (by have := copies_upper N p; omega)
    (Nat.div_pos (by omega) (by omega)) f g

#print axioms block_sum
#print axioms padding_extract


theorem localize_pad (hN : 16 ≤ N) (hp : 8*N ≤ p) {f : ZMod N → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ t : ZMod N, (∀ x, ‖padding p (localize f t) x‖ ≤ 1) ∧
      U 4 f / 1024 ≤ U 4 (padding p (localize f t)) := by
  obtain ⟨t,ht⟩ := localize_large hN f
  refine ⟨t, repeat_bound (localize_bound hf t), ?_⟩
  linarith [padding_U4 hp (localize_support f t)]

/-- A prime-order inverse assertion, with a freely chosen family of admissible tests. -/
def PrimeBound (T : (n : ℕ) → (ZMod n → ℂ) → Prop) (P : ℕ) (δ η : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
    (∀ x, ‖f x‖ ≤ 1) → δ ≤ U 4 f → ∃ g, T p g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ η ≤ corr f g

/-- Transfer without a prime threshold restriction. The resulting test has
exactly the translated cutoff form used by the suspension lemma. -/
theorem transfer_large {T : (n : ℕ) → (ZMod n → ℂ) → Prop} {P : ℕ} {δ η : ℝ}
    (hprime : PrimeBound T P (δ/1024) η) (hN : 16 ≤ N)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U 4 f) :
    ∃ (p : ℕ) (_ : Nat.Prime p), P ≤ p ∧ 8*N ≤ p ∧
      ∃ (t : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ),
        T p g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ η ≤ corr f (pullTest t m.val g) := by
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (max P (8*N))
  let _ : NeZero p := ⟨hq.ne_zero⟩
  obtain ⟨hp1,hp2⟩ := max_le_iff.mp hp
  obtain ⟨t,ht,hl⟩ := localize_pad hN hp2 hf
  obtain ⟨g,hg,hb,hc⟩ := hprime p hq hp1 _ ht
    ((div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 1024)).trans hl)
  obtain ⟨m,hm⟩ := padding_extract hp2 (localize f t) g
  refine ⟨p,hq,hp1,hp2,t,m,g,hg,hb,?_⟩
  rw [pullTest_corr]
  exact hc.trans hm

/-- Finite analytic transfer to every order. The two explicit closure hypotheses
are the entry points for a geometric realization of the tests. -/
theorem transfer {T : (n : ℕ) → (ZMod n → ℂ) → Prop} {P : ℕ} {δ η : ℝ}
    (hprime : PrimeBound T P (δ/1024) η) (R : (ZMod N → ℂ) → Prop)
    (hsmall : N < 16 → ∀ a : ZMod N, R (chi a))
    (hpull : ∀ p : ℕ, Nat.Prime p → P ≤ p → 8*N ≤ p →
      ∀ (t : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ),
        T p g → (∀ x, ‖g x‖ ≤ 1) → R (pullTest t m.val g))
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U 4 f) :
    ∃ g, R g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ min (δ/16) η ≤ corr f g := by
  by_cases hN : 16 ≤ N
  · obtain ⟨p,hp,hP,h8,t,m,g,hg,hb,hc⟩ := transfer_large hprime hN hf hu
    exact ⟨_, hpull p hp hP h8 t m g hg hb, fun x => pullTest_bound hb t x m.val,
      (min_le_right _ _).trans hc⟩
  · obtain ⟨a,ha⟩ := U_correlation (d := 4) (by decide) f
    refine ⟨chi (-a), hsmall (by omega) _, fun x => (norm_chi _ x).le, ?_⟩
    apply le_trans (min_le_left _ _)
    have hn : (N:ℝ) ≤ 16 := by exact_mod_cast (show N ≤ 16 by omega)
    have he : δ/16 ≤ U 4 f / N :=
      (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 16)).trans
        (div_le_div_of_nonneg_left (U_nonneg 4 f) (Nat.cast_pos.mpr (NeZero.pos N)) hn)
    simpa only [corr, chi_neg_left, hat] using he.trans ha

#print axioms localize_pad
#print axioms transfer_large
#print axioms transfer
end Cyclic.Gowers
