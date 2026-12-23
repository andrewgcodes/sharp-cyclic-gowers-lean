import DenomReturnRecords

/-! Use the box-error proposition on the moderate tag after the
variable rows have been replaced by one ordinary box. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}


variable {G : Type} [AddCommGroup G] [Fintype G] {C : ℕ}

def BoxTheorem (C : ℕ) := ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (A : G → Prop) (q : G → ℝ) (n d : ℕ) (K : ℝ) (P : Fin d → ℝ),
    2 ≤ n → d ≤ n → 2 ≤ K → K ≤ 2^n → Cyclic.symbols A q ≤ 2^n →
    size G^4/K ≤ num (Scalar.boxed A q n P) → Result A q K C (n^C) (n^C)

theorem box_theorem (rows : Rows) : ∃ C, BoxTheorem C := by
  obtain ⟨C,h⟩ := Scalar.box_result rows
  refine ⟨C,?_⟩
  intro G _ _ A q n d K P
  exact h G ℝ A q n d K P

def tagRow (a m b : ℕ) := rowBits a m ((b+1)*16)

def tagSize (a m b : ℕ) :=
  let r := tagRow a m b
  2 + r*r + activeBits r + (a+1) + b

theorem kill_tag (hbox : BoxTheorem C) (A : G → Prop) (q : G → ℝ)
    (E : Box G → Prop) (f : Box G → ℝ) (hv : Vary m f)
    (he : 1/2^a ≤ pr E) (hq : len (values q) ≤ 2^b)
    (hE : ∀ u, E u → internal A u ∧ delta q u = f u)
    (hp : Nat.Prime p) (ht : 2^(tagRow a m b) < p) (hann : ∀ x : Box G, p^e • x = 0) :
    Result A q 2 ((a+1)*C) ((tagSize a m b)^C) ((tagSize a m b)^C) := by
  have h₁ : len (values q)+1 ≤ 2^(b+1) := by
    rw [pow_succ]
    linarith only [hq,one_le_pow₀ (n := b) (by norm_num : (1:ℝ) ≤ 2)]
  have h₂ : len (vocab (values q) 8) ≤ 2^((b+1)*16) := by
    rw [pow_mul]
    exact (len_vocab _ _).trans (pow_le_pow_left₀ (add_nonneg (len_nonneg _) zero_le_one) h₁ _)
  have h₃ (u) (hu : E u) : f u ∈ vocab (values q) 8 := by
    rw [← (hE u hu).2]
    exact alt_vocab (n := 1) (fun i => q (vertex i u)) (fun _ => vocab_mem (value_mem q _))
  obtain ⟨k,hk,W,hW⟩ := constant_box hv he h₂ h₃ hp ht hann
  let r := tagRow a m b
  let n := tagSize a m b
  change k ≤ r*r at hk
  have hn : 2 ≤ n := by simp only [n,tagSize]; omega
  have hd : k ≤ n := by simp only [n,r,tagSize] at *; omega
  have ha : a+1 ≤ n := by simp only [n,tagSize]; omega
  have hb : b ≤ n := by simp only [n,tagSize]; omega
  have hc : activeBits r ≤ n := by simp only [r,n,tagSize]; omega
  have hs : Cyclic.symbols A q ≤ 2^n := by
    have hi := (symbols_le A q).trans (hq.trans (pow_le_pow_right₀ (by norm_num) hb))
    exact_mod_cast hi
  have hgood : 1/2^(a+1) ≤ pr (Scalar.boxed A q n W) := by
    apply hW.trans
    apply pr_mono
    rintro u ⟨hu,hw⟩
    refine ⟨(hE u hu).1,?_⟩
    rw [(hE u hu).2]
    exact hw.mono hc
  rw [popular,box_size] at hgood
  have hK : (2:ℝ) ≤ 2^(a+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ a+1 by omega)
  have hres := hbox G A q n k (2^(a+1)) W hn hd hK
    (pow_le_pow_right₀ (by norm_num) ha) hs hgood
  unfold Result at hres
  rw [← pow_mul] at hres
  exact hres

#print axioms kill_tag
end Cyclic.Denom.Return
end
