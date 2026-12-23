import OrdersMetricPairSubstitute
import OrdersReturnNearFourMerge

/-! Join the two visible row tuples in disjoint slots.
The fixed column has zero residue coordinates. The main
and residue parts have the same underlying formula. -/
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

section
def writePair (B : AxisFamily n Y) (c : Fin B.m → V × Vec d)
    (L : Vec m →ₗ[ℝ] (Fin B.m → V × Vec d)) (y : ZMod p)
    (a : V) (U : Vec l →ₗ[ℝ] V) (M D : ℕ) :
    BiForm (V × Vec d) (m+l) B.s :=
  moved B (M • c) ((M • L).comp (front m l)) (B.Z y)
    (D • (a,0)) (((D • (LinearMap.inl ℝ V (Vec d))).comp U).comp (back m l))

lemma write_eval (B : AxisFamily n Y) (c : Fin B.m → V × Vec d)
    (L : Vec m →ₗ[ℝ] (Fin B.m → V × Vec d)) (y : ZMod p)
    (a : V) (U : Vec l →ₗ[ℝ] V) (M D : ℕ) (x : Vec m) (w : Vec l) (z : ZMod p) :
    (writePair B c L y a U M D).eval (Fin.append x w) (B.Z z) =
      M • form B (c+L x) (B.Z z-B.Z y) + D • (a+U w,(0:Vec d)) := by
  rw [writePair,moved_eval]
  simp only [LinearMap.comp_apply,front_append,back_append,LinearMap.smul_apply,
    LinearMap.inl_apply,← smul_add]
  congr 1
  · simp only [form,Pi.smul_apply,smul_sum]
    exact sum_congr rfl fun i _ => smul_comm ..
  · simp

#print axioms write_eval
end

end Cyclic.Orders.Joint.MetricWord
end
