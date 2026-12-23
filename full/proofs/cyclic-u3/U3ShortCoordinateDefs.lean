import U3ShortDefs
import U3DenomDefs

/-! §3, hypotheses at the interface with the lattice counts. -/

noncomputable section
namespace Cyclic.U3.Short
open Module Finset
open Cube (len)
open Predict (graph)
open scoped Classical Pointwise
set_option autoImplicit false

def K {ι : Type} (p : ℕ) (a : ι) (L : Submodule ℤ (ι → ℤ)) : Submodule ℤ (ι → ℤ) where
  carrier := {x | x ∈ L ∧ (x a : ZMod p) = 0}
  zero_mem' := ⟨L.zero_mem,by simp⟩
  add_mem' := fun {x y} hx hy => ⟨L.add_mem hx.1 hy.1,by simp [hx.2,hy.2]⟩
  smul_mem' := fun m x hx => ⟨L.smul_mem m hx.1,by simp [hx.2]⟩

theorem mem_K {ι : Type} {p : ℕ} {a : ι} {L : Submodule ℤ (ι → ℤ)} {x : ι → ℤ} :
    x ∈ K p a L ↔ x ∈ L ∧ (x a : ZMod p) = 0 := Iff.rfl

def cost (c : ℕ) := 8*c^2 + c

def GraphCoordinates : Prop :=
  ∀ {ι : Type} [Fintype ι] {n p c : ℕ} [NeZero p], Nat.Prime p → 2 ≤ n →
    ∀ (A D : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (u : ZMod p → ι → ℤ)
      (a b : ι) (L : Submodule ℤ (ι → ℤ)),
    (∀ x ∈ D, u x a = (x.val : ℤ)) →
    (∀ x ∈ D, u x b = ((ξ x).val : ℤ)) →
    (∀ x ∈ D, ∀ y ∈ D, u x - u y ∈ L) →
    (∀ x ∈ D, ∀ y ∈ D, ∀ i, |(u x i : ℝ) - u y i| ≤ (p : ℝ)/32) →
    finrank ℤ L ≤ c*n →
    len (graph D u + graph D u) ≤ 2^(c*n)*len D →
    (p : ℝ)/2^(c*n) ≤ len D → D ⊆ A →
    Set.ncard {x : ι → ℤ | x ∈ K p a L ∧ ∀ i, |(x i : ℝ)| ≤ (p : ℝ)/32} ≤ 2^(c*n^2) →
    Denom.GraphInput (cost c) n A ξ

def FrequencyCoordinates : Prop :=
  ∀ {ι : Type} [Fintype ι] {n p c : ℕ} [NeZero p], Nat.Prime p → 2 ≤ n →
    ∀ (S D : Finset (ZMod p)) (u : ZMod p → ι → ℤ)
      (a : ι) (L : Submodule ℤ (ι → ℤ)),
    (∀ x ∈ D, u x a = (x.val : ℤ)) →
    (∀ x ∈ D, ∀ y ∈ D, u x - u y ∈ L) →
    (∀ x ∈ D, ∀ y ∈ D, ∀ i, |(u x i : ℝ) - u y i| ≤ (p : ℝ)/32) →
    finrank ℤ L ≤ c*n → D ⊆ S → D.Nonempty → len S / 2^(c*n) ≤ len D →
    Set.ncard {x : ι → ℤ | x ∈ L ∧ ∀ i, |(x i : ℝ)| ≤ (p : ℝ)/32} ≤ 2^(c*n^2) →
    Denom.FrequencyInput (cost c) n S

end Cyclic.U3.Short
end
