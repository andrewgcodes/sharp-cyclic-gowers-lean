import OrdersMetricReturnRecover

/-! Choose the prime cutoff simultaneously for
the slope chart and the fixed original column before any
group, error map or cover is supplied. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open NearFour.Metric (Close)
open NearFour (Lifts)
variable {V K : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup K]
    {Y : ZMod p → Vec s} [NeZero p] {B : AxisFamily n Y} {F : ZMod p → ZMod p → G}
    {U : Control G} {T : ZMod p → Prop} {f : G →+ K} {ρ : Vec r × Vec d →+ K}
    {cover : V →+ K} {R : ℝ} {q u : ℕ}
open ScaledPair (Pair)
open Response (Point)
open Response.Refine (Chosen)
open NearFour.PairProof (front back front_append back_append join_lifts)
variable {π : Vec r →+ G} {g : V →+ G} {Q H : ℝ} {M D : ℕ}
open ScaledPair (Extension unrow)
variable {v h a c : ℕ} {E : Point (ZMod p) → Prop} {i : Fin 3} {f₀ : ZMod p → ZMod p → G}


theorem stages :
    ∃ C A : ℕ, 1 ≤ C ∧ 1 ≤ A ∧ ∀ u : ℕ, 2 ≤ u → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      Scale.AffineAt u (C*u) p ∧
      ∀ {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
        {r m : ℕ}, r ≤ 2^u →
      ∀ (π : Vec r →+ G) (g : V →+ G), Function.Surjective g →
      ∀ {E : Point (ZMod p) → Prop} {i : Fin 3} {f₀ : ZMod p → ZMod p → G},
        Chosen π m E i f₀ → ColumnAt π g E i f₀ m (20*(C+1)*u) (A*u) := by
  obtain ⟨C,hC,h⟩ := Scale.affine_at
  obtain ⟨A,hA,ha⟩ := at_column (20*(C+1)) (by omega)
  refine ⟨C,A,hC,hA,fun u hu => ?_⟩
  obtain ⟨R,hR⟩ := h u hu
  obtain ⟨W,hW⟩ := ha u hu
  refine ⟨max R W,?_⟩
  intro p _ hp
  refine ⟨hR (by omega),?_⟩
  intro G V _ _ _ r m hr π g hg E i f₀ hf
  have hu' : u ≤ 20*(C+1)*u := Nat.le_mul_of_pos_left _ (by omega)
  exact hW (by omega) (hr.trans (Nat.pow_le_pow_right (by decide) hu')) π g hg hf

#print axioms stages

end Cyclic.Orders.Joint.MetricWord
end
