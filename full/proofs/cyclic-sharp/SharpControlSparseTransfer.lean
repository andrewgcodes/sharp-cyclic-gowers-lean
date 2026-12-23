import SharpControlSparseChart
import SharpControl

/-! Direct route from a finite list of split prime tests to the sharp
theorem. No shift embedding, cover, or periodicity of the lifted curves
is an assumption at this boundary. -/
noncomputable section
namespace Cyclic.Sharp
open Coord
open scoped Matrix BigOperators ComplexConjugate NNReal
set_option autoImplicit false

namespace Transfer

/-- Input before constructing the sparse embedding. The bound on ranks
is a sum, so a distinguished top form of quadratic rank is permitted. -/
structure SplitInput (s : Source) (a n : ℕ) where
  ι : Type
  κ : Type
  [fi : Fintype ι]
  [fk : Fintype κ]
  [de : DecidableEq ι]
  r : ℕ
  τ : ι
  C : ι → Matrix κ κ ℚ
  chart : Split s.G r τ C
  L : ℝ
  nonneg : 0 ≤ L
  decoder : s.G.Decoder 1 L s.F
  active : r ≤ a*n
  passive : Fintype.card κ ≤ a*n^2
  centers : Fintype.card ι ≤ a*n
  ranks : ∑ i, (C i - (C i)ᵀ).rank ≤ a*n^2

def SplitInput.ofRational {s : Source} {a n r : ℕ} {L : ℝ} {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] {τ : ι} {C : ι → Matrix κ κ ℚ}
    (S : RationalChart s.G r τ C) (hl : 0 ≤ L) (hF : s.G.Decoder 1 L s.F)
    (hr : r ≤ a*n) (hk : Fintype.card κ ≤ a*n^2) (hi : Fintype.card ι ≤ a*n)
    (hh : ∑ i, (C i - (C i)ᵀ).rank ≤ a*n^2) : SplitInput s a n where
  ι := ι
  κ := κ
  r := r
  τ := τ
  C := C
  chart := S.split
  L := L
  nonneg := hl
  decoder := hF
  active := hr
  passive := hk
  centers := hi
  ranks := hh

lemma SplitInput.cover {s : Source} {a n : ℕ} (h : SplitInput s a n) (hn : 1 ≤ n) :
    s.Cover ((6*a+2*a^2)*n^2) := by
  let _ := h.fi
  let _ := h.fk
  let _ := h.de
  exact h.chart.cover_dimension h.decoder h.nonneg hn h.active h.passive h.centers h.ranks

def SplitPrime : Prop :=
  ∃ a : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ (S : Finset Source) (P : ℕ),
    (∀ s ∈ S, Nonempty (SplitInput s a n)) ∧
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → eps n ≤ Gowers.U 4 f →
      ∃ s ∈ S, ∃ u : ZMod p → Vec s.d, s.G.Polynomial u ∧
        eps (a*n) ≤ ‖𝔼 x, f x * conj (s.F (u x))‖

theorem finite_of_split (hs : SplitPrime) : FinitePrime := by
  obtain ⟨a,ha⟩ := hs
  refine ⟨6*a+2*a^2,fun n hn => ?_⟩
  obtain ⟨S,P,hS,hP⟩ := ha n hn
  refine ⟨S,P,fun s h => (hS s h).some.cover (by omega),?_⟩
  intro p _ hp hP' f hf hu
  obtain ⟨s,h,u,hp',he⟩ := hP p hp hP' f hf hu
  have hk : a ≤ 6*a+2*a^2 := by omega
  exact ⟨s,h,u,hp',(eps_mono (Nat.mul_le_mul_right n hk)).trans he⟩
end Transfer

theorem upper_of_split (h : Transfer.SplitPrime) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ f : ZMod N → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
        ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (2/δ))^2 ∧
          ∃ G : Coord.Model d, G.Realized ∧ ∃ g : G.Point, g^N ∈ G.lattice ∧
            ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧ (∀ x, ‖F x‖ ≤ 1) ∧
              LipschitzWith L F ∧ G.WordLipschitz L F ∧
              (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (g ^ x.val)))‖ :=
  upper_of_finite (Transfer.finite_of_split h)

#print axioms Transfer.SplitInput.cover
#print axioms Transfer.finite_of_split
#print axioms upper_of_split
end Cyclic.Sharp
