import U3NetworkMoment

/-! # Small phase differences on a large spectrum, Section 3

For all moduli, the two-dimensional finite Fourier argument gives a
subset losing only a linear number of bits and a common spectrum losing
at most a quadratic number of bits beyond the initial cardinality.
No primality or ambient-density hypothesis is needed. -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic.U3Network
open Cube (len)
set_option autoImplicit false

lemma sumBound {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {u : ℝ}
    (h : len (A+A) ≤ u) :
    len (@Add.add _ (@Finset.add G (fun _ _ => Classical.propDecidable _) _) A A) ≤ u := by
  have he : (fun x y : G => Classical.propDecidable (x=y)) = (inferInstance : DecidableEq G) :=
    Subsingleton.elim _ _
  rw [he]
  exact h

lemma combine {a c n p : ℕ} [NeZero p] (hloss : loss a ≤ c) (hwidth : width a ≤ c)
    (hn : 2 ≤ n) (A : Finset (Plane p)) (ha : A.Nonempty)
    (hd : len (A+A) ≤ (2:ℝ)^(a*n) * len A) :
    ∃ S ⊆ A, len A / (2:ℝ)^(c*n) ≤ len S ∧
      ∃ Ω : Finset (Plane p), (p:ℝ)^2 / (len A * (2:ℝ)^(c*n^2)) ≤ len Ω ∧
        ∀ θ ∈ Ω, ∀ x ∈ S, ∀ y ∈ S, ‖chi θ (x-y) - 1‖ ≤ 1/32 := by
  obtain ⟨X,t,S,ht,hu,hs,hS,hc,he⟩ := select_law (a := a) hn ha (sumBound hd)
  refine ⟨S,hs,?_,spectrum (copies X t),?_,?_⟩
  · apply le_trans _ hS
    exact div_le_div_of_nonneg_left (Cube.len_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hloss))
  · apply le_trans _ (spectrum_size X ha ht he)
    have hl := Cube.len_pos ha
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    apply mul_le_mul_of_nonneg_left _ hl.le
    exact pow_le_pow_right₀ (by norm_num) (hu.trans
      (Nat.mul_le_mul_right _ hwidth))
  · intro θ hθ x hx y hy
    exact short_phase _ hθ (hc _ hx _ hy)

theorem omega : Omega := by
  intro a
  refine ⟨loss a + width a,?_⟩
  intro n p _ hn A ha hd
  exact combine (Nat.le_add_right _ _) (Nat.le_add_left _ _) hn A ha hd

#print axioms omega

end Cyclic.U3Network
end
