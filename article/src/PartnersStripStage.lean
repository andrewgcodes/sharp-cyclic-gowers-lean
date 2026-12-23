import PartnersStripAnalytic

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {p j d m : ℕ} {f g : H p j → ℝ} {X Y ell : Fin d → H p j → ℚ}
  {α : Fin d → ℝ} {U : H p j → H p j → ℝ} {C : H p j → Finset ℝ}


/-- The conclusion of the finite third-difference alphabet proposition.
The threshold depends only on the logarithmic alphabet bound. -/
def AlphabetBound (C : ℕ) (threshold : ℕ → ℕ) : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] {n p e : ℕ}, 2 ≤ n → Nat.Prime p →
    threshold n < p → (∀ x : G, p^e • x = 0) → ∀ q : G → ℝ,
    len (values (delta q)) ≤ (2:ℝ)^n →
    ∃ d ≤ n^C, ∃ (z : G → Fin d → ℚ) (A : (Fin d → ℚ) →ₗ[ℚ] ℝ) (t : G → ℝ),
      (∀ x i, |z x i| ≤ (2:ℚ)^(n^C)) ∧ (∀ b i, ∃ a : ℤ, delta z b i = (a:ℚ)) ∧
      len (values t) ≤ (2:ℝ)^(n^C) ∧ ∀ x, q x = A (z x) + t x

def Alphabet : Prop := ∃ C threshold, AlphabetBound C threshold

def alphabetArg (m : ℕ) := completedBits (stepBits m) + 2
def complexity (n : ℕ) := productBits (weightBits n)
def cost (C n : ℕ) := complexity n + (alphabetArg (complexity n))^C
def cut (θ : ℕ → ℕ) (n : ℕ) :=
  max (2^(n^50)) (max (2^((weightBits n)^50)) (θ (alphabetArg (complexity n))))

variable [NeZero p] {a b l n : ℕ} {θ : ℕ → ℕ}

/-- A common alphabet after completion suffices for the desired
description on 99 percent of the auxiliary group. -/
theorem apply_alphabet (hal : AlphabetBound a θ) (hp : Nat.Prime p)
    (ht : θ (alphabetArg m) < p) (h : Products m g) :
    Model (m + (alphabetArg m)^a) g := by
  obtain ⟨d,hd,X,Y,α,q,hX,hY,hq,hs⟩ := analytic h
  have hann : ∀ z : J p j, p^2 • z = 0 := annihilate (p^2) j
  have he : 2 ≤ alphabetArg m := Nat.le_add_left _ _
  obtain ⟨e,he,Q,L,t,hQ,hQ',ht,hread⟩ := hal he hp ht hann q
    (hs.mono (Nat.le_add_right _ 2))
  have hm : m ≤ m+(alphabetArg m)^a := Nat.le_add_right _ _
  have ha : (alphabetArg m)^a ≤ m+(alphabetArg m)^a := Nat.le_add_left _ _
  refine ⟨d,hd.trans hm,e,he.trans ha,X,Y,α,Q,L,t,fun i => (hX i).mono hm,
    fun i => (hY i).mono hm,fun x i => (hQ x i).trans (pow_le_pow_right₀ (by norm_num) ha),
    hQ',ht.trans (pow_le_pow_right₀ (by norm_num) ha),?_⟩
  apply le_trans _ hq
  apply pr_mono
  intro z hbad hgood
  apply hbad
  rw [reduced,Pi.sub_apply,Function.comp_apply,hread] at hgood
  rw [sub_eq_iff_eq_add.mp hgood]
  unfold Zsum
  abel

theorem Model.mono (hg : Model m g) (hm : m ≤ n) : Model n g := by
  obtain ⟨d,hd,e,he,X,Y,α,Q,L,t,hX,hY,hQ,hQ',ht,h⟩ := hg
  exact ⟨d,hd.trans hm,e,he.trans hm,X,Y,α,Q,L,t,fun i => (hX i).mono hm,
    fun i => (hY i).mono hm,fun x i => (hQ x i).trans (pow_le_pow_right₀ (by norm_num) hm),
    hQ',ht.trans (pow_le_pow_right₀ (by norm_num) hm),h⟩

theorem Description.mono {A : H p j → Prop} (h : Description a m A f)
    (ha : a ≤ b) (hm : m ≤ n) : Description b n A f := by
  obtain ⟨g,g',F,D,W,hg,hF,hD,herr,hparts,hw,hg',h⟩ := h
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha
  exact ⟨g,g',F,D,W,(div_le_div_of_nonneg_left (size_nonneg _) (by positivity) hp).trans hg,
    hF.trans hp,hD.trans hp,herr,hparts,hw,hg',h.mono hm⟩

lemma big_weight (n : ℕ) : n ≤ weightBits n :=
  (show n ≤ 360400*n from Nat.le_mul_of_pos_left _ (by decide)).trans
    ((((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _))

theorem stage {A : H p j → Prop} {F : Finset (H p j → ℝ)} {D : Finset ℝ}
    {T : H p j → Finset ℝ} {B : H p j → H p j → ℝ}
    (hal : AlphabetBound a θ) (hn : 2 ≤ n) (hp : Nat.Prime p) (ht : cut θ n < p)
    (ha : size (H p j)/2^n ≤ num (fun x => A x ∧ g x = f x))
    (hF : Few n F) (hD : Few n D) (herr : errors F ⊆ D)
    (hparts : parts g F D) (hB : ∀ x, LowDefect n (B x)) (hT : ∀ x, Few n (T x))
    (hrow : ∀ x, rowEquation (Cube.deriv g x) (B x) F (T x)) (h : Matches n B F) :
    Description (360400*n) (cost a n) A f := by
  have h' := max_lt_iff.mp ht
  obtain ⟨W,F',D',hF',hD',herr',hparts',hw,hg⟩ :=
    corrected hn hp h'.1 (annihilate p j) hF hD herr hparts hB hT hrow h
  have h'' := max_lt_iff.mp h'.2
  have hu := products (hn.trans (big_weight n)) hp h''.1 (annihilate p j) hg
  have hmodel := apply_alphabet hal hp h''.2 hu
  have hle : n ≤ 360400*n := Nat.le_mul_of_pos_left _ (by decide)
  exact ⟨g,_,F',D',W,(div_le_div_of_nonneg_left (size_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hle)).trans ha,hF',hD',herr',hparts',hw,fun _ => rfl,hmodel⟩

#print axioms apply_alphabet
#print axioms stage

end Cyclic.Partners.Strip
end
