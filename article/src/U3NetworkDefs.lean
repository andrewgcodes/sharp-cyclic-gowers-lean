import CubeHierarchy
import GowersFourier

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic.U3Network
open Cube (len)
set_option autoImplicit false

abbrev Plane (p : ℕ) := ZMod p × ZMod p

variable {p : ℕ} [NeZero p]

def chi (θ x : Plane p) := Gowers.chi θ.1 x.1 * Gowers.chi θ.2 x.2

@[simp] theorem norm_chi (θ x : Plane p) : ‖chi θ x‖ = 1 := by
  simp [chi]

@[simp] theorem chi_zero (θ : Plane p) : chi θ 0 = 1 := by simp [chi]

theorem chi_add (θ x y : Plane p) : chi θ (x+y) = chi θ x * chi θ y := by
  simp only [chi,Prod.fst_add,Prod.snd_add,Gowers.chi_add]
  ring

theorem chi_sub (θ x y : Plane p) : chi θ (x-y) = chi θ x * conj (chi θ y) := by
  simp only [chi,Prod.fst_sub,Prod.snd_sub,Gowers.chi_sub,map_mul]
  ring

theorem chi_orthogonal (x : Plane p) :
    (∑ θ, chi θ x) = if x = 0 then (p:ℂ)^2 else 0 := by
  rcases x with ⟨x,y⟩
  rw [Fintype.sum_prod_type]
  simp only [chi,← mul_sum,← sum_mul,Gowers.chi_orthogonal]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [hx,hy,sq,show ((x,y) = (0 : Plane p)) ↔ x = 0 ∧ y = 0 by simp]

theorem chi_swap (x y : Plane p) : chi x y = chi y x := by
  simp only [chi,Gowers.chi,mul_comm x.1 y.1,mul_comm x.2 y.2]

def Omega : Prop :=
  ∀ a : ℕ, ∃ c : ℕ, ∀ {n p : ℕ} [NeZero p], 2 ≤ n →
    ∀ A : Finset (Plane p), A.Nonempty → len (A+A) ≤ (2:ℝ)^(a*n)*len A →
      ∃ S ⊆ A, len A / (2:ℝ)^(c*n) ≤ len S ∧
      ∃ Ω : Finset (Plane p), (p:ℝ)^2 / (len A * (2:ℝ)^(c*n^2)) ≤ len Ω ∧
        ∀ θ ∈ Ω, ∀ x ∈ S, ∀ y ∈ S, ‖chi θ (x-y) - 1‖ ≤ 1/32

#print axioms chi_orthogonal

end Cyclic.U3Network
end
