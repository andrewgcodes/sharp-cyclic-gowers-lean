import U3PartnersDefs

/-! Section 3. Interfaces for the original coordinates, splitting into
digits, and the two applications. Widths and dimensions use binary units. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.U3.Denom
open Cube (len)
open Predict (graph InBox)
set_option autoImplicit false

variable {n c d p r : ℕ} [NeZero p]

def affine (β : Fin d → ℝ) (s : Fin d → ℤ) (x : ZMod p) (i : Fin d) : ℝ :=
  β i + (s i:ℝ) * x.val / p

def Graph (a n : ℕ) (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) : Prop :=
  ∃ d ≤ a*n, ∃ D ⊆ A, ∃ (v : ZMod p → Fin d → ℤ) (C : ℝ)
      (α β : Fin d → ℝ) (s : Fin d → ℤ) (lo : Fin d → ℝ),
    (p:ℝ)/2^(a*n) ≤ len D ∧ len (D.image v) ≤ 2^(a*n^2) ∧
    len (graph D v + graph D v) ≤ 2^(a*n)*len D ∧
    (∀ x ∈ D, ∀ i, (v x i).natAbs ≤ 2^n) ∧
    (∀ x ∈ D, ∀ i, Int.fract (affine β s x i) ∈ Set.Ico (lo i) (lo i+1/4)) ∧
    ∀ x ∈ D, ((ξ x).val : ℝ)/p =
      C + ∑ i, α i * (Int.fract (affine β s x i) + (v x i:ℝ))

def GraphInput (c n : ℕ) (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) : Prop :=
  ∃ r ≤ c*n, ∃ D ⊆ A, ∃ (W : Fin r → ℕ) (z : ZMod p → Fin r → ℤ)
      (u v : Fin r → ZMod p) (C : ℝ) (α : Fin r → ℝ),
    (p:ℝ)/2^(c*n) ≤ len D ∧ (∏ i, (1+W i)) ≤ 2^(c*n^2) ∧
    len (graph D z + graph D z) ≤ 2^(c*n)*len D ∧
    (∀ x ∈ D, ∀ i, (z x i).natAbs ≤ p*W i) ∧
    (∀ x ∈ D, ∀ i, (z x i : ZMod p) = u i + v i*x) ∧
    ∀ x ∈ D, ((ξ x).val:ℝ) = C + ∑ i, α i * (z x i:ℝ)

def FrequencyInput (c n : ℕ) (S : Finset (ZMod p)) : Prop :=
  ∃ r ≤ c*n, ∃ D ⊆ S, ∃ (W : Fin r → ℕ) (z : ZMod p → Fin r → ℤ)
      (C : ZMod p) (b : Fin r → ZMod p),
    len S / 2^(c*n) ≤ len D ∧ (∏ i, (1+W i)) ≤ 2^(c*n^2) ∧
    (∀ x ∈ D, ∀ i, (z x i).natAbs ≤ W i) ∧
    ∀ x ∈ D, x = C + ∑ i, z x i • b i

def GraphStage : Prop := ∀ a : ℕ, ∃ (c : ℕ) (θ : ℕ → ℕ),
  ∀ {n p : ℕ} [NeZero p], 2 ≤ n → p.Prime → θ n < p →
    ∀ (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
      (p:ℝ)/2^(a*n) ≤ len A →
      len (graph A (fun x => ((ξ x).val:ℤ)) + graph A (fun x => ((ξ x).val:ℤ))) ≤
        2^(a*n)*len A → GraphInput c n A ξ

def FrequencyStage : Prop := ∀ a : ℕ, ∃ (c : ℕ) (θ : ℕ → ℕ),
  ∀ {n p : ℕ} [NeZero p], 2 ≤ n → p.Prime → θ n < p →
    ∀ S : Finset (ZMod p), S.Nonempty → len (S+S) ≤ 2^(a*n)*len S →
      len S ≤ 2^(a*n^2) → FrequencyInput c n S

def GraphTheorem : Prop := ∀ a : ℕ, ∃ (b : ℕ) (θ : ℕ → ℕ),
  ∀ {n p : ℕ} [NeZero p], 2 ≤ n → p.Prime → θ n < p →
    ∀ (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
      (p:ℝ)/2^(a*n) ≤ len A →
      len (graph A (fun x => ((ξ x).val:ℤ)) + graph A (fun x => ((ξ x).val:ℤ))) ≤
        2^(a*n)*len A → Graph b n A ξ

def FrequencyTheorem : Prop := ∀ a : ℕ, ∃ (b : ℕ) (θ : ℕ → ℕ),
  ∀ {n p : ℕ} [NeZero p], 2 ≤ n → p.Prime → θ n < p →
    ∀ S : Finset (ZMod p), S.Nonempty → len (S+S) ≤ 2^(a*n)*len S →
      len S ≤ 2^(a*n^2) → ∃ d ≤ b*n, ∃ γ : Fin d → ZMod p, ∃ T ⊆ S,
        len S / 2^(b*n) ≤ len T ∧ ∀ x ∈ T, InBox (b*n) γ x

end Cyclic.U3.Denom
end
