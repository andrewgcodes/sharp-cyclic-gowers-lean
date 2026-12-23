import SharpDenomSparseBilin
import SharpDenomSparseIndex

/-! Dimension accounting for the simultaneous embedding. Each central
coordinate receives its own block of pairs, counted with multiplicity.
No padding by the maximum rank across blocks is used. -/

noncomputable section
namespace Cyclic.Sharp.Sparse
open Finset
open scoped Classical Matrix
set_option autoImplicit false

variable {ι κ R : Type} {r : ℕ}
variable {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}


abbrev PairIndex (t : ι → ℕ) := Σ i, Fin (t i)
abbrev Index (κ : Type) (t : ι → ℕ) := κ ⊕ PairIndex t ⊕ PairIndex t ⊕ ι

def coordinates (κ : Type) (t : ι → ℕ) (R : Type) : Point κ t R ≃ (Index κ t → R) where
  toFun w := Sum.elim w.x (Sum.elim (fun u => w.s u.1 u.2)
    (Sum.elim (fun u => w.tcoord u.1 u.2) w.v))
  invFun f := ⟨fun j => f (.inl j),fun i h => f (.inr (.inl ⟨i,h⟩)),
    fun i h => f (.inr (.inr (.inl ⟨i,h⟩))),fun i => f (.inr (.inr (.inr i)))⟩
  left_inv _ := rfl
  right_inv f := by
    funext j
    rcases j with j | ⟨i,h⟩ | ⟨i,h⟩ | i <;> rfl

theorem lattice_coordinates [Ring R] (w : Point κ t R) :
    Lattice w ↔ ∀ j, Whole (coordinates κ t R w j) := by
  constructor
  · rintro ⟨hx,hs,ht,hv⟩ (j | ⟨i,h⟩ | ⟨i,h⟩ | i)
    · exact hx j
    · exact hs i h
    · exact ht i h
    · exact hv i
  · intro h
    exact ⟨fun j => h (.inl j),fun i u => h (.inr (.inl ⟨i,u⟩)),
      fun i u => h (.inr (.inr (.inl ⟨i,u⟩))),fun i => h (.inr (.inr (.inr i)))⟩

variable [Fintype κ] [Fintype ι]

theorem pair_count (t : ι → ℕ) : Fintype.card (PairIndex t) = ∑ i, t i := by
  rw [Fintype.card_sigma]
  exact sum_congr rfl fun i _ => Fintype.card_fin _

theorem index_count (κ : Type) [Fintype κ] (t : ι → ℕ) : Fintype.card (Index κ t) =
    Fintype.card κ + 2 * (∑ i, t i) + Fintype.card ι := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,pair_count]
  omega

theorem coordinate_dimension (κ : Type) [Fintype κ] (t : ι → ℕ) (R : Type) [Field R] :
    Module.finrank R (Index κ t → R) = Fintype.card κ + 2*(∑ i, t i) + Fintype.card ι := by
  rw [Module.finrank_pi,index_count]

/-- All fields are available for the very same integer data. -/
theorem embedding (C : ι → Matrix κ κ ℚ) (t : ι → ℕ)
    (h : ∀ i, (C i - (C i)ᵀ).rank ≤ t i) :
    ∃ M : Data C t, ∀ (R : Type) [Field R] [CharZero R],
      Function.Injective (fun z : (κ → R) × (ι → R) => M.cover z.1 z.2) ∧
      (∀ (x y : κ → R) (v w : ι → R),
        M.cover (x+y) (fun i => v i + w i + rationalBil (C i) x y) =
          target (M.cover x v) (M.cover y w)) ∧
      (∀ (x : κ → R) (v : ι → R), Lattice (M.cover x v) ↔
        (∀ j, ∃ a : ℤ, x j = (M.q:R)*a) ∧ ∀ i, Whole (v i)) ∧
      Module.finrank R (Index κ t → R) = Fintype.card κ + 2*(∑ i, t i) + Fintype.card ι := by
  obtain ⟨M⟩ := sparse C t h
  refine ⟨M,?_⟩
  intro R _ _
  refine ⟨?_,M.cover_mul,M.cover_lattice,coordinate_dimension _ _ _⟩
  intro x y hxy
  obtain ⟨h₁,h₂⟩ := M.cover_inj hxy
  exact Prod.ext h₁ h₂

#print axioms lattice_coordinates
#print axioms coordinate_dimension
#print axioms embedding
#print axioms alternating_bilinear

end Cyclic.Sharp.Sparse
end
