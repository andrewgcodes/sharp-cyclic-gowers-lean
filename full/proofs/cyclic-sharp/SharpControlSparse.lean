import SharpControlSparseRegular
import SharpControlSparseRoot
import SharpDenomNilDimension

/-!
# Sparse shift embedding and transfer

One matrix factorization per central direction suffices. The ambient
dimension counts these factorizations by their total size, plus a linear
array for each centre and a single quadratic array for the top.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse
open scoped Matrix
set_option autoImplicit false
variable {d r n a D D' : ℕ} {ι κ : Type} [Fintype κ] [Fintype ι]
  [DecidableEq ι] {G : Model d} {τ : ι} {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}
  {L : ℝ} {s : Source}

lemma Source.Cover.mono (h : s.Cover D) (hd : D ≤ D') : s.Cover D' := by
  obtain ⟨hi,m,hm,h⟩ := h
  exact ⟨hi,m,hm.trans hd,h⟩

namespace Split

theorem embed_injective (S : Split G r τ C) (M : Data C t) : Function.Injective (S.embed M) :=
  (S.embed_filtered M).injective (S.embed_detect M)

theorem embedding (S : Split G r τ C) (M : Data C t) :
    let J := Shift.model κ t r τ
    let φ := S.embed M
    J.Rationality 2 ∧ J.PresentationHeight 1 ∧
      Filtered G J φ ∧ Continuous φ ∧ Function.Injective φ ∧
      (∀ g, RatVec g → RatVec (φ g)) ∧ (∀ g, integral (φ g) → integral g) ∧
      ScaledAxes φ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ g h, G.dist g h ≤ K * J.dist (φ g) (φ h) := by
  have hr := Shift.sharp_heights κ t r τ
  have hs := (S.embed_filtered M).scaledAxes (fun i => S.embed_rational M (axis_rat i))
  exact ⟨hr.1,hr.2,S.embed_filtered M,S.embed_continuous M,S.embed_injective M,
    fun _ => S.embed_rational M,S.embed_detect M,hs,
    (S.embed_filtered M).inverse_bound (S.embed_continuous M) (S.embed_detect M) hs⟩

theorem cover (S : Split s.G r τ C) (M : Data C t)
    (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L) :
    s.Cover (Shift.dim κ t r) := by
  have hh := Shift.heights κ t r τ
  exact Source.cover_of_rational hF hL le_rfl hh.1 hh.2 (S.embed_filtered M)
    (S.embed_continuous M) (S.embed_detect M) (fun i => S.embed_rational M (axis_rat i))

theorem cover_rank (S : Split s.G r τ C) (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L) :
    s.Cover (Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r) := by
  obtain ⟨M⟩ := Sparse.sparse C (fun i => (C i - (C i)ᵀ).rank) (fun _ => le_rfl)
  exact S.cover M hF hL

theorem cover_dimension (S : Split s.G r τ C) (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L)
    (hn : 1 ≤ n) (hr : r ≤ a*n) (hk : Fintype.card κ ≤ a*n^2)
    (hi : Fintype.card ι ≤ a*n) (hh : ∑ i, (C i - (C i)ᵀ).rank ≤ a*n^2) :
    s.Cover ((6*a+2*a^2)*n^2) :=
  (S.cover_rank hF hL).mono (Nil.rank_to_dimension C r hn hr hk hi hh)

theorem cover_option {C' : Option ι → Matrix κ κ ℚ} (S : Split s.G r none C')
    (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L)
    (hn : 1 ≤ n) (hr : r ≤ a*n) (hk : Fintype.card κ ≤ a*n^2)
    (hi : Fintype.card ι ≤ a*n) (hh : ∀ i, (C' (some i) - (C' (some i))ᵀ).rank ≤ a*n) :
    let A := a + a^2 + 1
    s.Cover ((6*A+2*A^2)*n^2) :=
  (S.cover_rank hF hL).mono (Nil.option_dimension C' r hn hr hk hi hh)

#print axioms embedding
#print axioms cover_rank
#print axioms cover_dimension
#print axioms cover_option
end Split
end Cyclic.Sharp.Transfer
