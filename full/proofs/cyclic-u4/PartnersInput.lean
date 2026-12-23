import PartnersObserved
import DenomExactGrowth

/-! Connect the vocabulary and row identities from the hierarchy to
the individual and single-input coordinate theorems. -/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners
open Counting Cube Network.Compare
set_option autoImplicit false
open Short Records
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n m b k d r : ℕ} {K R : ℝ} {B : H → H → V} {S : H → Prop}
  {W : Fin k → V} {T : H → Vec d} {P : H → Map d V} {U : H → Fin r → V}
  {A₁ A₂ A₃ : H → Forms (X d)} {Z Z' : Forms (X d)} {L : Finset V}
  {J₁ J₂ J₃ : Triple H → Map d V} {E : Triple H → Prop}

open Short.Individual
variable {F : Finset (H → V)} {A : Finset V}

theorem rational_doubling (h : len (defects T) ≤ K) :
    len (cloud T + cloud T) ≤ K * len (cloud T) := by
  rw [mul_comm]
  have hsum : cloud T + cloud T ⊆ cloud T + defects (Short.rat ∘ T) := by
    intro u hu
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hu
    have pre {z} (hz : z ∈ cloud T) : ∃ i, (Short.rat ∘ T) i = z := by
      let : DecidableEq (Fin d → ℚ) := fun a b => Classical.propDecidable (a = b)
      obtain ⟨i,_,hi⟩ := mem_image.mp hz
      exact ⟨i,hi⟩
    obtain ⟨i,rfl⟩ := pre hx
    obtain ⟨j,rfl⟩ := pre hy
    exact mem_add.mpr ⟨_,value_mem (Short.rat ∘ T) (i+j),_,defect_mem (Short.rat ∘ T) i j,
      by unfold defect; abel⟩
  apply ((len_mono hsum).trans (len_add _ _)).trans
  apply mul_le_mul_of_nonneg_left _ (len_nonneg _)
  apply le_trans _ h
  apply defect_size_mono
  intro x y u v he
  have hcast (i j) : defect (Short.rat ∘ T) i j = Short.rat (defect T i j) := by
    ext l
    simp [defect,Short.rat]
  rw [hcast,hcast,he]

omit [AddCommGroup H] in
theorem from_columns
    (h : ∀ a, S a → ∃ (Q : Fin d → V) (u w : H → V), (∀ i, Q i ∈ A) ∧
      len (values u) ≤ K ∧ ∀ x, Network.Box (2^n) W (w x) ∧
        B a x = Network.ev Q (T x) + w x + u x) :
    ∃ P : H → Map d V, (∀ a, S a → BoundedColumns A (P a)) ∧ Observed n K B S T P W := by
  choose! Q u w hQ hu hB using h
  refine ⟨fun a => Fintype.linearCombination ℚ (Q a),?_,?_⟩
  · intro a ha i
    rw [Fintype.linearCombination_apply_single,one_smul]
    exact hQ a ha i
  · intro a ha
    refine ⟨u a,hu a ha,?_⟩
    intro x
    dsimp only
    rw [evaluate_int,(hB a ha x).2]
    unfold Network.ev
    convert (hB a ha x).1 using 1
    abel

omit [Module ℚ V] in
lemma enlarge_available (ha : Available K B F) (h : K ≤ R) : Available R B F := by
  intro x y
  obtain ⟨p,hp,hm⟩ := ha x y
  exact ⟨p,hp,le_trans hm h⟩

/-- The exponent for K is independent of both coordinate dimension
and alphabet size. The additive term in inputHeight accommodates log K. -/
def inputLoss : ℕ := 1300000 * 5
def inputHeight (n : ℕ) := (n^1300000)^673 + n * inputLoss

set_option exponentiation.threshold 1300001 in
theorem individual_rows (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n)
    (ha : A.card ≤ 2^n) (hF : len F ≤ K) (hB : ∀ a x, B a x ∈ A)
    (hf : ∀ p ∈ F, values p ⊆ A) (hbd : ∀ a, len (defects (B a)) ≤ K)
    (hfd : ∀ p ∈ F, len (defects p) ≤ K) (hrow : Available K B F) :
    Cover B (K^inputLoss) stageLoss stageExpense
      (stageRank (inputHeight n)) (stageBits (inputHeight n)) := by
  have hA : len A ≤ 2^n := by unfold len; exact_mod_cast ha
  have hn' : n ≤ n^1300000 := Nat.le_self_pow (by decide) _
  have hk' : K ≤ K^1300000 := pow_ge hk (by decide)
  have ha' := ha.trans (Nat.pow_le_pow_right (by decide) hn')
  have ht (a : H) : len (values (B a)) ≤ 2^n :=
    (len_mono (image_subset_iff.mpr (fun x _ => hB a x))).trans hA
  have h₁ (a) : ∃ (U : Fin (n^1300000) → V) (b : H → Vec (n^1300000)) (t : H → V),
      (∀ x, Small (2^(n^1300000)) (b x)) ∧ len (values t) ≤ K^1300000 ∧
      ∀ x, B a x = Network.ev U (b x) + t x := by
    obtain ⟨U,b,t,hb,ht,_,he⟩ := Short.individual (B a) hn hk hkn (hbd a) (ht a)
    exact ⟨U,b,t,hb,ht,he⟩
  obtain ⟨S,T,k,W,L,hS,hT,hdef,_,hW,hL,hcov⟩ :=
    Network.common_input (hn.trans hn') (hk.trans hk') le_rfl le_rfl B F A ha' hB
      (hF.trans hk') (enlarge_available hrow hk') h₁
      (fun p hp => Short.individual p hn hk hkn (hfd p hp) ((len_mono (hf p hp)).trans hA))
  have h673 : n^1300000 ≤ (n^1300000)^673 := Nat.le_self_pow (by decide) _
  have hN : (n^1300000)^673 ≤ inputHeight n := Nat.le_add_right _ _
  have hd := h673.trans hN
  have h2 := hn.trans (hn'.trans hd)
  have h5 : K^1300000 ≤ K^inputLoss := pow_ge (hk.trans hk') (by decide : 1 ≤ 5) |>.trans_eq
    (pow_mul K 1300000 5).symm
  have hcost : K^inputLoss ≤ 2^(inputHeight n) := by
    apply (pow_le_pow_left₀ (zero_le_two.trans hk) hkn inputLoss).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  rw [← pow_mul] at hcov
  obtain ⟨P,hP,hobs⟩ := from_columns hcov
  have g : Given (inputHeight n) (K^inputLoss) B S T P W := by
    refine ⟨h2,(hk.trans hk').trans h5,hd,fun x i =>
      (hT x i).trans (Nat.pow_le_pow_right (by decide) hd),
      rational_doubling (hdef.trans h5),?_⟩
    exact fun a ha => (hobs a ha).mono hN le_rfl
  have hs' : size H / K^inputLoss ≤ num S := by
    apply le_trans _ hS
    apply div_le_div_of_nonneg_left (size_nonneg H) (pow_pos (pow_pos (by linarith : 0 < K) _) _)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (one_le_two.trans hk) (by decide)
  have hL' := hL.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hn.trans hn')) (by decide : 17 ≤ 673)).trans hN))
  exact observed_rows g hcost (hW.trans hN) ((hF.trans hk').trans h5)
    (enlarge_available hrow (hk'.trans h5)) hs' hL' hP

#print axioms from_columns
#print axioms individual_rows

end Cyclic.Partners
end
