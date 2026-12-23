import DenomExactPalette
import ShortIndividual

/-! Apply the individual-coordinate theorem to the hierarchy's family.
Only a power of K enters the expense of selecting tags. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Exact
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {a b c d e n : ℕ} {K : ℝ}


def scale (a : ℕ) := 2*(a+a)+1
def indRank (a n : ℕ) := (n*scale a)^208000
def indBits (a n : ℕ) := (n*scale a)^1300000
def tagLoss (a : ℕ) := scale a*1300000

theorem vocab_bound (S : Finset V) (hn : 2 ≤ n) (hs : len S ≤ 2^n) (a : ℕ) :
    len (vocab S a) ≤ 2^(n*scale a) := by
  have h : len S+1 ≤ (2:ℝ)^(n*2) := by
    have h₁ : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    have h₂ : len S+1 ≤ (2:ℝ)^(n+1) := by rw [pow_succ]; linarith
    exact h₂.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  apply (len_vocab S a).trans
  apply (pow_le_pow_left₀ (add_nonneg (len_nonneg _) zero_le_one) h (a+a)).trans
  rw [← pow_mul,mul_assoc]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem model_of_spoken [Module ℚ V] (p : H → V) {S : Finset V}
    (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n) (hs : len S ≤ 2^n)
    (hp : spoken S a p) (hd : len (defects p) ≤ K^a) :
    HasModel (indRank a n) (indBits a n) (K^(tagLoss a)) p := by
  have ha : 1 ≤ scale a := by unfold scale; omega
  obtain ⟨_,hm,hu,hl⟩ := lift_scale ha hn hk hkn
  have he := hd.trans (pow_le_pow_right₀ (by linarith : 1 ≤ K)
    (show a ≤ scale a by unfold scale; omega))
  have hv := (len_mono (spoken_range hp)).trans (vocab_bound S hn hs a)
  obtain ⟨U,z,t,hz,ht,_,heq⟩ := Short.individual_padded p hm hu hl he hv
    (show (n*scale a)^208000 ≤ indRank a n by rfl)
  rw [← pow_mul] at ht
  refine ⟨U,values t,ht,?_⟩
  intro x
  exact ⟨t x,value_mem t x,z x,hz x,sub_eq_iff_eq_add.mpr (heq x)⟩

def eventLoss (a b : ℕ) := metricLoss (pairLoss a b)*8 + paletteLoss a (tagLoss a)

theorem integral_stage [Module ℚ V] {A : H → Prop} {g : H → V}
    {S D : Finset V} {P : Finset (H → V)}
    (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n) (hs : len S ≤ 2^n)
    (ha : size H/K^(metricLoss (pairLoss a b)) ≤ num A)
    (hp : len P ≤ K^a) (hd : len D ≤ K^a)
    (herr : errors P ⊆ D) (hw : ∀ p ∈ P, spoken S a p) (hg : parts g P D) :
    ∃ (E : Box H → Prop) (U : Fin (1+paletteRank (indRank a n)) → V),
      1/K^(eventLoss a b) ≤ pr E ∧
      ∀ u, E u → internal A u ∧ IBox (indBits a n) U (delta g u) := by
  apply frozen hk ha hp hd hg
  intro p h
  apply model_of_spoken p hn hk hkn hs (hw p h)
  exact (len_mono (show defects p ⊆ D from
    fun _ he => herr (mem_biUnion.mpr ⟨p,h,he⟩))).trans hd

#print axioms model_of_spoken
#print axioms integral_stage

end Cyclic.Denom.Exact
end
