import OrdersMetricPairSimultaneous

/-! The source error ball may itself be a product
scaled by arbitrary positive integers. Keeping the scale in
the map prevents any factor from the largest axis length. -/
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
open ScaledPair (Extension Source)
open Response (Point)
open Response.Refine (Chosen)
variable {J K B D v u : ℕ}
open Response.TripleSlope (companion)
open NearFour.Metric (Close)
open NearFour.Slope (Quad alt4)
variable {V : Type} [AddCommGroup V] [Module ℝ V] {π : Vec r →+ G} {g : V →+ G}
    {i : Fin 3} {f : ZMod p → ZMod p → G} {E E' : Point (ZMod p) → Prop}


variable {ρ : Vec d →+ G} {N : Fin r → ℕ}

theorem chosen_bundle [NeZero p] {u : ZMod p → ZMod p → Fin r → G}
    (h : Chosen (Scale.bundle ρ N) m E i u) :
    Chosen (Scale.flatten (Scale.bundle ρ N) 1) m E i u := by
  have hh (x) : Close (Scale.bundle ρ N) (2^m) x →
      Close (Scale.flatten (Scale.bundle ρ N) 1) (2^m) x := by
    rw [Scale.error_iff _ zero_lt_one (by positivity),one_mul]
    exact id
  exact ⟨fun z q hx => hh _ (h.1 z q hx),fun z q hx => hh _ (h.2 z q hx)⟩

lemma at_scale {x : Fin r → G} (hN : ∀ i, 1 ≤ N i)
    (h : Close (Scale.flatten (Scale.bundle ρ N) 1) (2^m) x) (i : Fin r) :
    Close ρ ((2:ℝ)^m/N i) (x i) := by
  rw [Scale.error_iff _ zero_lt_one (by positivity),one_mul] at h
  exact (Scale.entries hN (by positivity)).mp h i

#print axioms chosen_bundle
#print axioms at_scale

end Cyclic.Orders.Joint.MetricWord
end
