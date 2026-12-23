import GowersDyadic

/-! Quantitative prime theorem conditional only on the geometric inputs.
Apply gluing and diagonal restriction twice, then extract one character. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

open scoped ComplexConjugate
variable {T : Family} {D : Geometry} {A B n : ℕ}

theorem bit_mono {a b : ℕ} (h : a ≤ b) : bit b ≤ bit a :=
  one_div_le_one_div_of_le (by positivity) (two_pow_real h)

theorem bit_pow (a b : ℕ) : bit a ^ b = bit (a*b) := by
  simp only [bit, one_div, inv_pow, pow_mul]

theorem bit_pos (n : ℕ) : 0 < bit n := by unfold bit; positivity

theorem energy_from_U (d : ℕ) {f : ZMod p → ℝ}
    (h : bit n ≤ U (d+1) (fun x => ↑(f x))) :
    bit (n*2^(d+1)) ≤ energy (S (d := d) f) := by
  rw [← bit_pow, energy, S_sq]
  exact pow_le_pow_left₀ (bit_pos _).le h _

theorem unit_product {α : Type} {f g : α → ℝ} (hf : unit f) (hg : unit g) :
    unit (fun x => f x * g x) := by
  intro x
  rw [abs_mul]
  exact mul_le_one₀ (hf x) (abs_nonneg _) (hg x)

theorem assembled_unit [Fact (Nat.Prime p)] {F₃ : X p 3 → ℝ} {F₂ : X p 2 → ℝ}
    (h₃ : unit F₃) (h₂ : unit F₂) (a₃ : X p 3) (b₃ : Fin (copiesDiag 3) → ZMod p)
    (a₂ : X p 2) (b₂ : Fin (copiesDiag 2) → ZMod p) (ξ : ZMod p) :
    Bdd (assembled F₃ F₂ a₃ b₃ a₂ b₂ ξ) := by
  intro x
  rw [assembled, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
    norm_chi, mul_one]
  exact unit_product (diagonalProduct_bound h₃ a₃ b₃) (diagonalProduct_bound h₂ a₂ b₂) x

theorem assembled_corr [Fact (Nat.Prime p)] (f : ZMod p → ℝ)
    (F₃ : X p 3 → ℝ) (F₂ : X p 2 → ℝ) (a₃ : X p 3) (b₃ : Fin (copiesDiag 3) → ZMod p)
    (a₂ : X p 2) (b₂ : Fin (copiesDiag 2) → ZMod p) (ξ : ZMod p) :
    corr (fun x => ↑(f x)) (assembled F₃ F₂ a₃ b₃ a₂ b₂ ξ) =
      ‖hat (fun x => ↑(f x * diagonalProduct F₃ a₃ b₃ x * diagonalProduct F₂ a₂ b₂ x)) ξ‖ := by
  simp only [corr, assembled, hat, Complex.ofReal_mul, mul_assoc]

def firstCost (A : ℕ) := 2*16*A*copiesDiag 3
def secondCost (A : ℕ) := firstCost A * 8
def finalCost (A : ℕ) := secondCost A * A * copiesDiag 2 * 2

theorem costs_pos (hA : 1 ≤ A) : 32 ≤ secondCost A := by
  rw [secondCost, firstCost, show copiesDiag 3 = 36 by decide]
  omega

/-- The prime bound for the real part or imaginary part of the original input. -/
theorem prime_real (ht : ProductInput T) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hg : Dyadic T A B) :
    ∃ E : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → ∀ {f : ZMod p → ℝ}, unit f → bit n / 2 ≤ U 4 (fun x => ↑(f x)) →
      ∃ g : ZMod p → ℂ, T (n^E) g ∧ Bdd g ∧ bit (n*finalCost A) ≤ corr (fun x => ↑(f x)) g := by
  obtain ⟨c,hc⟩ := ht.product
  let e := (secondCost A + 1) * B
  refine ⟨e*c,fun n hn => ?_⟩
  have hs := costs_pos hA
  have hn1 : n*32 ≤ n*secondCost A := Nat.mul_le_mul_left _ hs
  obtain ⟨P₃,h₃⟩ := hg (n*32) (by omega)
  obtain ⟨P₂,h₂⟩ := hg (n*secondCost A) (by omega)
  refine ⟨max 4 (max P₃ P₂),?_⟩
  intro p hp hlarge f hf hu
  obtain ⟨hp4,h'⟩ := max_le_iff.mp hlarge
  obtain ⟨hp3,hp2⟩ := max_le_iff.mp h'
  have hu' : bit (n*2) ≤ U (3+1) (fun x => ↑(f x)) := by
    apply le_trans (bit_mono (show n+1 ≤ n*2 by omega))
    rw [bit, pow_succ, div_mul_eq_div_div]
    exact hu
  have hs3 := energy_from_U 3 hu'
  rw [Nat.mul_assoc] at hs3
  obtain ⟨F₃,hF₃,hb₃,hv₃⟩ := h₃ hp3 hp.out (d := 2) (by decide) (by decide) hf hs3
  obtain ⟨a₃,b₃,hu₃⟩ := diagonal_lemma (by decide : 0 < 3) hp4 hf
    (bit_pos _).le (B := F₃) hv₃
  let g₃ := diagonalProduct F₃ a₃ b₃
  let f₃ := fun x => f x * g₃ x
  have hf₃ : unit f₃ := unit_product hf (diagonalProduct_bound hb₃ a₃ b₃)
  have hu₃' : bit (n * firstCost A) ≤ U (2+1) (fun x => ↑(f₃ x)) := by
    rw [bit_pow] at hu₃
    rw [firstCost, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact hu₃
  have hs2 := energy_from_U 2 hu₃'
  rw [Nat.mul_assoc] at hs2
  obtain ⟨F₂,hF₂,hb₂,hv₂⟩ := h₂ hp2 hp.out (d := 1) (by decide) (by decide) hf₃ hs2
  obtain ⟨a₂,b₂,hu₂⟩ := diagonal_lemma (by decide : 0 < 2) (by omega : 2 < p) hf₃
    (bit_pos _).le (B := F₂) hv₂
  let g₂ := diagonalProduct F₂ a₂ b₂
  let f₂ := fun x => f₃ x * g₂ x
  have hf₂ : unit f₂ := unit_product hf₃ (diagonalProduct_bound hb₂ a₂ b₂)
  obtain ⟨ξ,hξ⟩ := U2_correlation (f := fun x => ↑(f₂ x)) (fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hf₂ x)
  have hn2 : n*secondCost A ≤ n^(secondCost A + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left hn _))
  have hb : (n*secondCost A)^B ≤ n^e := by
    rw [show e = (secondCost A + 1) * B from rfl, pow_mul]
    exact Nat.pow_le_pow_left hn2 B
  have hb' : 2 ≤ n^e := by
    have hne : 1 ≤ e := Nat.mul_pos (Nat.succ_pos _) hB
    exact hn.trans (le_self_pow₀ (by omega) (by omega))
  have hprod := hc hp4 hb' (ht.mono hF₃ ((Nat.pow_le_pow_left hn1 B).trans hb))
    (ht.mono hF₂ hb) a₃ b₃ a₂ b₂ ξ
  refine ⟨assembled F₃ F₂ a₃ b₃ a₂ b₂ ξ, ?_, assembled_unit hb₃ hb₂ a₃ b₃ a₂ b₂ ξ, ?_⟩
  · rwa [pow_mul]
  · rw [assembled_corr]
    apply le_trans _ hξ
    apply le_trans _ (pow_le_pow_left₀ (pow_nonneg (bit_pos _).le _) hu₂ 2)
    rw [bit_pow,bit_pow,finalCost]
    simp only [Nat.mul_assoc,le_refl]

#print axioms prime_real


theorem prime (hg : GeometryInput D T) (hp : ProductInput T) : PrimeConclusion T := by
  obtain ⟨A,B,hA,hB,hd⟩ := dyadic hg
  obtain ⟨E,he⟩ := prime_real hp hA hB hd
  let C := max E (finalCost A)
  refine ⟨C,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := he n hn
  refine ⟨P,?_⟩
  intro p _ hq hlarge f hf hu
  let _ : Fact (Nat.Prime p) := ⟨hq⟩
  let R := fun g : ZMod p → ℂ => T (n^E) g ∧ Bdd g
  have hreal (r : ZMod p → ℝ) (hr : unit r) (hr' : bit n / 2 ≤ U 4 (fun x => ↑(r x))) :
      ∃ g, R g ∧ bit (n*finalCost A) ≤ corr (fun x => ↑(r x)) g := by
    obtain ⟨g,ht,hb,hc⟩ := hP hlarge hr hr'
    exact ⟨g,⟨ht,hb⟩,hc⟩
  have hconj (g : ZMod p → ℂ) (h : R g) : R (fun x => conj (g x)) :=
    ⟨hp.conjugate h.1, fun x => by rw [Complex.norm_conj]; exact h.2 x⟩
  obtain ⟨g,⟨ht,hb⟩,hc⟩ := real_reduction 4 hreal hconj hf hu
  exact ⟨g,hp.mono ht (Nat.pow_le_pow_right (by omega) (le_max_left _ _)),hb,
    (bit_mono (Nat.mul_le_mul_left n (le_max_right E _))).trans hc⟩

#print axioms prime
end Cyclic.Gowers.Glue
