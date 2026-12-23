import PartnersRankCommon

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Rank
open Counting Cube Denom.Exact
set_option autoImplicit false
open Network.Compare
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n L a b c d e k r m : ℕ} {K : ℝ} {B : H → H → V}
  {F : Finset (H → V)} {A : Finset V}

def budgetBits (a b c e n : ℕ) := outputBits c (enlarged a b e (n*scale a))

theorem budget_growth (a b c e : ℕ) : Growth (budgetBits a b c e) := by
  have h := Growth.base.mul (Growth.const (scale a))
  have hi := (h.add ((Growth.const b).mul h)).add (h.pow b)
  have one := Growth.const 1
  have hp : Growth (fun n => enlarged a b e (n*scale a)) :=
    ((hi.add ((Growth.const 100000).mul ((one.add hi).pow 2))).add (hi.pow e)).add
      (h.mul (Growth.const (loss a b)))
  have hr : Growth (fun n => resultBits (enlarged a b e (n*scale a))) :=
    (((((hp.pow 81).pow 10).pow 5).pow 60).pow 9).pow 60
  have hm := ((hr.pow 25).pow 25).pow 25
  have ha := ((hm.add hm).add one).mul hm
  have hb := ((ha.add (hm.mul hm)).add ((((hm.pow 10).pow fullBits).add one).mul hm)).pow c
  exact (((hm.add ((hb.add hb).add one)).pow 5).add hm).add one

theorem absolute (a b c e : ℕ) : ∃ r : ℕ,
    generators a b c ≤ r ∧ loss a b*c ≤ r ∧ loss a b*stageExpense ≤ r ∧
    ∀ n, 2 ≤ n → budgetBits a b c e n ≤ n^r := by
  obtain ⟨u,hu⟩ := budget_growth a b c e
  refine ⟨generators a b c + loss a b*c + loss a b*stageExpense + u,by omega,
    by omega,by omega,?_⟩
  exact fun n hn => (hu _ hn).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem sharp_cover (hi : IndividualAt a b) (hc : CommonAt e) (hm : MixedAt fullLoss c)
    (hn : 2 ≤ n) (hl : 1 ≤ L) (hln : L ≤ n) (hk : 2 ≤ K) (hkl : K ≤ 2^L)
    (ha : A.card ≤ 2^n) (hF : len F ≤ K^a) (hB : ∀ i x, B i x ∈ A)
    (hf : ∀ f ∈ F, values f ⊆ A) (hbd : ∀ i, len (defects (B i)) ≤ K^a)
    (hfd : ∀ p ∈ F, len (defects p) ≤ K^a) (hrow : Available (K^a) B F) :
    Cover B K (loss a b*c) (loss a b*stageExpense) (generators a b c * L^2)
      (outputBits c (enlarged a b e n)) := by
  obtain ⟨S,T,k,W,D,P,g,hw,hs,hD,hP⟩ := get_common hi hc hn hl hln hk hkl
    ha hF hB hf hbd hfd hrow
  have hl' : 1 ≤ L*loss a b := hl.trans
    (Nat.le_mul_of_pos_right L (by unfold loss; omega))
  have hlm : L*loss a b ≤ enlarged a b e n :=
    (Nat.mul_le_mul_right _ hln).trans (Nat.le_add_left _ _)
  have hK : K^(loss a b) ≤ 2^(L*loss a b) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (zero_le_two.trans hk) hkl _
  have hk' : k ≤ enlarged a b e n := by
    have hd : b*L ≤ radius b n := (Nat.mul_le_mul_left _ hln).trans (by unfold radius; omega)
    apply (hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_left hd 1) 2))).trans
    unfold enlarged
    omega
  have h₁ := pow_le_pow_right₀ (one_le_two.trans hk) (show a ≤ loss a b by unfold loss; omega)
  have h := sharp_observed hm g hK hl' hlm hk' (hF.trans h₁)
    (enlarge_available hrow h₁) hs hD hP
  obtain ⟨d,hd,Q,Y,C,hy,hc,hq⟩ := h
  rw [← pow_mul] at hy
  simp only [← pow_mul] at hc
  exact ⟨d,hd.trans (count_bound hl hw),Q,Y,C,hy,hc,hq⟩

theorem rows_of_common (hm : Mixed) (hc : ∃ e, CommonAt e) : RowsRank := by
  intro a
  obtain ⟨b,hi⟩ := individual_at hm a
  obtain ⟨e,he⟩ := hc
  obtain ⟨c,hc⟩ := mixed_at hm fullLoss
  obtain ⟨r,hr,hmass,htag,hbits⟩ := absolute a b c e
  refine ⟨r,?_⟩
  intro H V _ _ _ _ n L K S B F D hn hl hln hk hkl hS hF hD _ herr hf hB _ _ hbd hrow
  have hA : (vocab S a).card ≤ 2^(n*scale a) := by
    have h := vocab_bound S hn hS a
    unfold len at h
    exact_mod_cast h
  have hfd (p) (hp : p ∈ F) : len (defects p) ≤ K^a :=
    (len_mono (show defects p ⊆ D from
      fun _ hv => herr (mem_biUnion.mpr ⟨p,hp,hv⟩))).trans hD
  have hn' : n ≤ n*scale a := Nat.le_mul_of_pos_right _ (by unfold scale; omega)
  obtain ⟨d,hd,Q,Y,C,hy,ht,hq⟩ := sharp_cover hi he hc (hn.trans hn') hl (hln.trans hn') hk
    hkl hA hF hB (fun p hp => spoken_range (hf p hp)) hbd hfd hrow
  have hk' := one_le_two.trans hk
  have hp := zero_lt_one.trans_le hk'
  refine ⟨d,hd.trans (Nat.mul_le_mul_right _ hr),Q,Y,C,?_,
    fun x => (ht x).trans (pow_le_pow_right₀ hk' htag),?_⟩
  · exact (div_le_div_of_nonneg_left (size_nonneg _) (by positivity)
      (pow_le_pow_right₀ hk' hmass)).trans hy
  · intro x hx y
    obtain ⟨v,hv,hw⟩ := hq x hx y
    exact ⟨v,hv,hw.mono (hbits n hn)⟩

#print axioms budget_growth
#print axioms sharp_cover
#print axioms rows_of_common

end Cyclic.Partners.Rank
end
