import SharpShortExpansion
import Mathlib.Data.Nat.Prime.Infinite

/-! Exact transfer for trigonometric polynomials. The grid threshold
is uniform in the coefficients, and the rank and mass are unchanged. -/

noncomputable section
namespace Cyclic.Sharp
open Finset MeasureTheory UnitAddTorus
open scoped ComplexConjugate BigOperators
set_option autoImplicit false

variable {k d p j : ℕ}

theorem embed_vertex [NeZero p] (z : GridArgs p k d) (w : Finset (Fin k)) :
    Gowers.vertex (embedArgs p k d z).1 (embedArgs p k d z).2 w =
      embed p d (Gowers.vertex z.1 z.2 w) := by
  rw [embedArgs_apply,Gowers.vertex,Gowers.vertex,map_add,map_sum]

lemma embed_cube [NeZero p] (S : Finset (Z d)) (c : Poly d) (z : GridArgs p k d) :
    cubeFn k (trig S c) (embedArgs p k d z) =
      Gowers.cube (fun _ : Finset (Fin k) => synth p S c) z.1 z.2 := by
  simp only [cubeFn,Gowers.cube,embed_vertex,embed_trig]

theorem torusAvg_exact (k : ℕ) (S : Finset (Z d)) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], P ≤ p → ∀ c : Poly d,
      torusAvg k (trig S c) =
        Gowers.mixed (fun _ : Finset (Fin k) => synth p S c) := by
  have h := Expansion.trig_cube (k := k) S
  obtain ⟨P,hP⟩ := h.exact_grid
  refine ⟨P,?_⟩
  intro p _ hp c
  have he := hP p hp c
  rw [integral_prod _ (h.integrable c),Gowers.expect_prod] at he
  simp only [embed_cube] at he
  exact he

theorem torusU_exact (k : ℕ) (S : Finset (Z d)) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], P ≤ p → ∀ c : Poly d,
      torusU k (trig S c) = Gowers.U k (synth p S c) := by
  obtain ⟨P,hP⟩ := torusAvg_exact k S
  refine ⟨P,?_⟩
  intro p _ hp c
  rw [torusU,Gowers.U,hP p hp]

def TrigRank (k j : ℕ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ {d : ℕ} (S : Finset (Z d)) (c : Poly d),
    (∀ x, ‖trig S c x‖ ≤ 1) → eps n ≤ torusU k (trig S c) →
      ∃ W : Finset (Z d), rank W ≤ C*n^j ∧ eps (C*n) ≤ mass (mFourierCoeff (trig S c)) W

theorem trig_rank (h : FiniteRank k j) : TrigRank k j := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro n hn d S c h₁ hu
  obtain ⟨P,hP⟩ := hC n hn S
  obtain ⟨Q,hQ⟩ := torusU_exact k S
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max P Q)
  have : NeZero p := ⟨hprime.ne_zero⟩
  have hb (x) : ‖synth p S c x‖ ≤ 1 := (congrArg norm (embed_trig S c x).symm).le.trans (h₁ _)
  rw [hQ p (le_trans (le_max_right _ _) hp)] at hu
  obtain ⟨W,hW,hr,hm⟩ := hP p hprime (le_trans (le_max_left _ _) hp) c hb hu
  refine ⟨W,hr,hm.trans_eq (sum_congr rfl ?_)⟩
  intro i hi
  rw [trig_coeff S c (hW hi)]

#print axioms torusAvg_exact
#print axioms torusU_exact
#print axioms trig_rank
end Cyclic.Sharp
end
