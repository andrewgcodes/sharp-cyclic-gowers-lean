import U3GowersLift
import U3DenomDefs

/-! Selection of a popular graph with small doubling, in ordinary
integer representatives without changing the chosen frequencies. -/
noncomputable section
open Finset
open scoped Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Analytic
open Counting
set_option autoImplicit false
open Cyclic.Gowers
variable {p n : ℕ} [NeZero p]

omit [NeZero p] in
theorem points_card {V : Type} (f : ZMod p → V) (A : Finset (ZMod p)) :
    (Cube.points f A).card = A.card := by
  have he := Cube.len_points f A
  unfold Cube.len at he
  exact_mod_cast he

omit [NeZero p] in
theorem subset_points {V : Type} (f : ZMod p → V) {A : Finset (ZMod p)}
    {T : Finset (ZMod p × V)} (h : T ⊆ Cube.points f A) :
    ∃ B ⊆ A, Cube.points f B = T := by
  let B := T.image Prod.fst
  have ht {x} (hx : x ∈ T) : x.1 ∈ A ∧ f x.1 = x.2 := by
    have he := h hx
    simp only [Cube.points,mem_image] at he
    obtain ⟨y,hy,rfl⟩ := he
    exact ⟨hy,rfl⟩
  refine ⟨B,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (ht hy).1
  · ext ⟨x,y⟩
    simp only [Cube.points,mem_image,Prod.mk.injEq,B]
    constructor
    · rintro ⟨_,⟨⟨z,t⟩,hz,rfl⟩,rfl,rfl⟩
      rw [(ht hz).2]
      exact hz
    · intro hxy
      exact ⟨x,⟨(x,y),hxy,rfl⟩,rfl,(ht hxy).2⟩

theorem graph_energy {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {A : Finset (ZMod p)} {ξ : ZMod p → ZMod p} {η : ℝ} (hη : 0 ≤ η)
    (ha : η * p ≤ A.card) (hm : ∀ a ∈ A, η ≤ mass f a (ξ a)) :
    η^8 * (p:ℝ)^3 ≤
      2 * ((Cube.points (vertical ξ) A).addEnergy (Cube.points (vertical ξ) A) : ℝ) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have h := graph_moment hf hη ha hm
  rw [phase_energy, le_div_iff₀ (by positivity)] at h
  exact h.trans (energy_vertical A ξ)

theorem two_mono {a b : ℕ} (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) h

theorem graph {n p : ℕ} [NeZero p] (hn : 2 ≤ n) {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hu : 1/(2:ℝ)^n ≤ U 3 (fun x => ↑(f x))) :
    ∃ (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
      (p:ℝ)/2^(2000*n) ≤ A.card ∧
      (∀ a ∈ A, 1/(2:ℝ)^(2000*n) ≤ mass f a (ξ a)) ∧
      ((Cube.points (vertical ξ) A + Cube.points (vertical ξ) A).card:ℝ) ≤
        2^(2000*n) * A.card := by
  obtain ⟨A,ξ,hA,hξ⟩ := peaks hf (by positivity) hu
  have heta : ((1:ℝ)/2^n)^8/2 = 1/2^(n*8+1) := by
    rw [div_pow,one_pow,← pow_mul,← div_mul_eq_div_div,← pow_succ]
  rw [heta,div_mul_eq_mul_div,one_mul] at hA
  simp only [heta] at hξ
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let S := Cube.points (vertical ξ) A
  have hs : S.card = A.card := points_card _ _
  have hs0 : S.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (by rw [hs]; exact lt_of_lt_of_le (by positivity) hA : (0:ℝ) < S.card))
  have he : (S.card:ℝ)^3 / 2^(69*n) ≤ (S.addEnergy S:ℝ) := by
    have h := graph_energy hf (by positivity : 0 ≤ (1:ℝ)/2^(n*8+1))
      (by rw [div_mul_eq_mul_div,one_mul]; exact hA) hξ
    rw [div_pow,one_pow,← pow_mul,div_mul_eq_mul_div,one_mul] at h
    have he : (p:ℝ)^3 / 2^((n*8+1)*8+1) ≤ (S.addEnergy S:ℝ) := by
      rw [pow_succ (2:ℝ), div_mul_eq_div_div, div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ 2]
      exact h
    apply le_trans _ he
    rw [hs]
    have ha : A.card ≤ p := (card_le_univ A).trans_eq (ZMod.card _)
    exact div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ha) _) (by positivity)
      (two_mono (by omega))
  obtain ⟨T,ht,h1,h2⟩ := bsg hs0 hn (by decide : 1 ≤ 69) he
  obtain ⟨B,hB,hB'⟩ := subset_points (vertical ξ) ht
  rw [hs,← hB',points_card] at h1
  rw [← hB',points_card] at h2
  refine ⟨B,ξ,?_,?_,?_⟩
  · apply le_trans _ h1
    apply le_trans _ (div_le_div_of_nonneg_right hA (by positivity))
    rw [← div_mul_eq_div_div,← pow_add]
    exact div_le_div_of_nonneg_left hp.le (by positivity) (two_mono (by omega))
  · exact fun a ha => (one_div_le_one_div_of_le (by positivity) (two_mono (by omega :
      n*8+1 ≤ 2000*n))).trans (hξ a (hB ha))
  · exact h2.trans (mul_le_mul_of_nonneg_right (two_mono (by omega)) (Nat.cast_nonneg _))

#print axioms graph
end Cyclic.U3.Analytic
