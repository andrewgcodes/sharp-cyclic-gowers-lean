import PartnersInput

/-! # Derivative rows, Proposition 7.1

Arithmetic costs and density losses have separate explicit bounds through
the last step. Only then is a single exponent chosen, before the ambient
group, vector space, or height and loss parameters are supplied. -/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners
open Counting Cube Network.Compare
set_option autoImplicit false

open Denom.Exact (Growth scale lift_scale vocab_bound RowCover Rows)

def rank (a n : ℕ) := stageRank (inputHeight (n * scale a))
def bits (a n : ℕ) := stageBits (inputHeight (n * scale a))
def density (a : ℕ) := scale a * inputLoss * stageLoss
def tags (a : ℕ) := scale a * inputLoss * stageExpense

set_option exponentiation.threshold 1300001 in
theorem polynomial (a : ℕ) : Growth (rank a) ∧ Growth (bits a) := by
  have h₀ := Growth.base.mul (Growth.const (scale a))
  have hi : Growth (fun n => inputHeight (n * scale a)) :=
    ((h₀.pow 1300000).pow 673).add (h₀.mul (Growth.const inputLoss))
  have h₁ : Growth (fun n => resultBits (inputHeight (n * scale a))) :=
    (((((hi.pow 81).pow 10).pow 5).pow 60).pow 9).pow 60
  have hm := ((h₁.pow 25).pow 25).pow 25
  have one := Growth.const 1
  have hα := ((hm.add hm).add one).mul hm
  have hq := (hα.mul (Growth.const fullLoss)).pow 208000
  have hr := (hm.mul hm).add (one.add hq)
  have hb := (((((hm.pow 10).pow fullBits).add one).mul hm).add one).mul
    ((Growth.const 64).mul hq)
  exact ⟨(hm.mul hr).add hm,(((hm.add (hb.add one)).pow 5).add hm).add one⟩

theorem absolute (a : ℕ) :
    ∃ b : ℕ, density a ≤ b ∧ tags a ≤ b ∧
      ∀ n : ℕ, 2 ≤ n → rank a n ≤ n^b ∧ bits a n ≤ n^b := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := polynomial a
  refine ⟨density a + tags a + c + d,by omega,by omega,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  exact ⟨(hc n hn).trans (Nat.pow_le_pow_right hp (by omega)),
    (hd n hn).trans (Nat.pow_le_pow_right hp (by omega))⟩

#print axioms absolute

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
  {a b n : ℕ} {K : ℝ} {B : H → H → V} {S D : Finset V} {F : Finset (H → V)}

/-- A version with separate parameters. The row defect and vocabulary
bounds suffice, without further assumptions on the values at zero. -/
theorem rows_explicit [Module ℚ V]
    (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n) (hS : len S ≤ 2^n)
    (hF : len F ≤ K^a) (hD : len D ≤ K^a) (herr : errors F ⊆ D)
    (hf : ∀ p ∈ F, spoken S a p) (hB : ∀ x, spoken S a (B x))
    (hbd : ∀ x, len (defects (B x)) ≤ K^a) (hrow : Available (K^a) B F) :
    Cover B K (density a) (tags a) (rank a n) (bits a n) := by
  obtain ⟨_,hn',hk',hkn'⟩ := lift_scale (show 1 ≤ scale a by unfold scale; omega) hn hk hkn
  have ha := pow_le_pow_right₀ (one_le_two.trans hk) (show a ≤ scale a by unfold scale; omega)
  have hA : (vocab S a).card ≤ 2^(n * scale a) := by
    have h := vocab_bound S hn hS a
    unfold len at h
    exact_mod_cast h
  have hfd (p) (hp : p ∈ F) : len (defects p) ≤ K^(scale a) :=
    (len_mono (show defects p ⊆ D from
      fun _ hv => herr (mem_biUnion.mpr ⟨p,hp,hv⟩))).trans (hD.trans ha)
  have h := individual_rows hn' hk' hkn' hA (hF.trans ha) hB
    (fun p hp => spoken_range (hf p hp)) (fun x => (hbd x).trans ha) hfd
    (enlarge_available hrow ha)
  unfold Cover at h
  rw [← pow_mul K,← pow_mul K,← pow_mul K] at h
  exact h

omit [AddCommGroup H] in
lemma promote (hk : 2 ≤ K) (hd : density a ≤ b) (ht : tags a ≤ b)
    (hs : rank a n ≤ n^b ∧ bits a n ≤ n^b)
    (h : Cover B K (density a) (tags a) (rank a n) (bits a n)) :
    RowCover B K n b := by
  obtain ⟨j,hj,W,Y,C,hy,hc,he⟩ := h
  have hp : 0 < K := by linarith
  refine ⟨j,hj.trans hs.1,W,Y,C,?_,fun x =>
    (hc x).trans (pow_le_pow_right₀ (one_le_two.trans hk) ht),?_⟩
  · exact (div_le_div_of_nonneg_left (size_nonneg _) (by positivity)
      (pow_le_pow_right₀ (one_le_two.trans hk) hd)).trans hy
  · intro x hx y
    obtain ⟨v,hv,hw⟩ := he x hx y
    exact ⟨v,hv,hw.mono hs.2⟩

/-- Proposition 7.1 in the exact form used by the common-denominator stage. -/
theorem rows : Rows := by
  intro a
  obtain ⟨b,hd,ht,hs⟩ := absolute a
  refine ⟨b,?_⟩
  intro H V _ _ _ _ n K S B F D hn hk hkn hS hF hD _ herr hf hB _ _ hbd hrow
  exact promote hk hd ht (hs n hn) (rows_explicit hn hk hkn hS hF hD herr hf hB hbd hrow)

#print axioms rows_explicit
#print axioms rows

end Cyclic.Partners
end
