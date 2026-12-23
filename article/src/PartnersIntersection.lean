import PartnersSampling
import ShortForms

/-! Independent sparse intersection. Recover a short generating family by
retaining precisely the intersections on the successful part of the event. -/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners
open Counting Cube Network.Compare
set_option autoImplicit false

open Short Records
variable {I J H : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [AddCommGroup H] [Fintype H] {d n m : ℕ} {K : ℝ}

theorem retained (S : Finset (X d)) (hs : S.Nonempty) (hk : 2 ≤ K)
    (hd : len (S+S) ≤ K * len S) (F : I × J → Prop) (hf : 1/K ≤ pr F)
    (A : I → Forms (X d)) (B : J → Forms (X d))
    (ha : ∀ i, rangeSize S (A i) ≤ K) (hb : ∀ j, rangeSize S (B j) ≤ K)
    (hab : ∀ i j, ShortForms m (A i ⊓ B j)) :
    ∃ W : Forms (X d), Inexpensive m (K^(10^12 : ℕ)) S W ∧
      1/K^(3*10^12 : ℕ) ≤ pr (fun z => F z ∧ A z.1 ⊓ B z.2 ≤ W) := by
  have hp : 0 < K := by linarith
  obtain ⟨U,hu,he⟩ := rational_intersection S hs K hk hd (Law.unif I) (Law.unif J)
    F (by rw [uniform_product]; exact hf) A B ha hb
  let E := fun z : I × J => F z ∧ A z.1 ⊓ B z.2 ≤ U
  let W := spanAll A B E
  have hle : W ≤ U := iSup_le fun z => z.property.2
  rw [show (10:ℝ)^12 = ↑(10^12 : ℕ) by norm_num, Real.exp_nat_mul,Real.exp_log hp] at hu
  rw [uniform_product,Real.exp_neg,show (3:ℝ)*10^12 = ↑(3*10^12 : ℕ) by norm_num,
    Real.exp_nat_mul,Real.exp_log hp,← one_div] at he
  refine ⟨W,⟨ShortForms.iSup (fun z => hab _ _),(rangeSize_mono S hle).trans hu⟩,he.trans ?_⟩
  apply pr_mono
  intro z hz
  exact ⟨hz.1,le_iSup (fun w : {z // E z} => A w.val.1 ⊓ B w.val.2) ⟨z,hz⟩⟩

#print axioms retained

def stepLoss : ℕ := 6 * (3*10^12)

lemma pow_ge {a : ℕ} (hk : 2 ≤ K) (ha : 1 ≤ a) : K ≤ K^a := by
  simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ K) ha

lemma nat_ge {a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) : n ≤ n^a := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) ha

theorem retain_partner (S : Finset (X d)) (hs : S.Nonempty) (hk : 2 ≤ K)
    (hd : len (S+S) ≤ K * len S) (E : Triple H → Prop) (he : 1/K ≤ pr E)
    (A : H → Forms (X d)) (B : Triple H → Forms (X d)) (C : Forms (X d))
    (ha : ∀ i, rangeSize S (A i) ≤ K) (hb : ∀ j, rangeSize S (B j) ≤ K^6)
    (hc : Inexpensive m K S C)
    (hab : ∀ i j, ShortForms m (A i ⊓ B j)) :
    ∃ (W : Forms (X d)) (w : H) (F : Triple H → Prop),
      Inexpensive m (K^stepLoss) S W ∧ C ≤ W ∧ 1/K^stepLoss ≤ pr F ∧
      ∀ t, F t → E t ∧ E (t.1,w,t.2.1+t.2.2-w) ∧
        A t.1 ⊓ B (t.2.1,t.2.2,w) ≤ W := by
  have hp : 0 < K := by linarith
  have h6 : K ≤ K^6 := pow_ge hk (by decide)
  have hm : 1/K^6 ≤ pr (both E) := by
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) he 2).trans (both_mass E))
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide))
  obtain ⟨U,hu,hf⟩ := retained S hs (hk.trans h6)
    (hd.trans (mul_le_mul_of_nonneg_right h6 (len_nonneg _))) (both E) hm A B
    (fun i => (ha i).trans h6) hb hab
  obtain ⟨w,hw⟩ := freeze (fun z => both E z ∧ A z.1 ⊓ B z.2 ≤ U)
  rw [← pow_mul] at hf
  refine ⟨U ⊔ C,w,_,(hu.sup hc).mono le_rfl ?_,le_sup_right,hf.trans hw,?_⟩
  · rw [← pow_mul,← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  · rintro t ⟨⟨h,h'⟩,ht⟩
    exact ⟨h,h',ht.trans le_sup_left⟩

#print axioms retain_partner

end Cyclic.Partners
end
