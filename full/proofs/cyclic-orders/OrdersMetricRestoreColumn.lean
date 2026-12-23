import OrdersMetricRestoreSlice

/-! Use the original companion function on the
fixed column. Its hereditary hypothesis holds on the
actual retained triples, with the original metric radius. -/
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


open ScaledPair (unit_of dilate)
open Response.Refine (shadow)

theorem at_column (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
      {r m : ℕ}, r ≤ 2^(A*n) →
    ∀ (π : Vec r →+ G) (g : V →+ G), Function.Surjective g →
    ∀ {D : Point (ZMod p) → Prop} {i : Fin 3} {f : ZMod p → ZMod p → G},
    Chosen π m D i f → ∀ (y : ZMod p) (S : ZMod p → Prop), eps (A*n) ≤ pr S →
    (∀ x, S x → shadow D i x y) →
    ∃ (Q : ZMod p → Prop) (M a : ℕ) (Z : ZMod p → Vec a) (c : V) (L : Vec a →ₗ[ℝ] V),
      (∀ x, Q x → S x) ∧ eps (C*n) ≤ pr Q ∧ 1 ≤ M ∧ M ≤ 2^(C*n) ∧ Lifts (C*n) Z ∧
      ∀ x, Q x → Close π (2^(m+C*n)) (M • f x y - g (c+L (Z x))) := by
  obtain ⟨C,hC,h⟩ := NearFour.Metric.mixed (4*A) (by omega)
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨R,hR⟩ := h n hn
  refine ⟨R,?_⟩
  intro p _ hp G V _ _ _ r m hr π g hg D i f hf y S hs hS
  have hu : eps (4*A*n) ≤ pr (NearFour.Metric.Good (dilate π (2^m)) S (fun x => f x y)) := by
    rw [mul_assoc]
    refine (Total.abundant S hs).trans (pr_mono ?_)
    rintro ⟨x,z,w⟩ ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨h₁,h₂,h₃,h₄⟩,unit_of (by positivity)
      (hf.1 y _ ⟨hS _ h₁,hS _ h₂,hS _ h₃,hS _ h₄⟩)⟩
  have hr' := hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right n (by omega : A ≤ 4*A)))
  obtain ⟨Q,M,a,Z,c,L,h₀,hq,hM,hM',hZ,he⟩ :=
    hR hp hr' (dilate π (2^m)) (AddMonoidHom.id G) g hg S _ hu
  refine ⟨Q,M,a,Z,c,L,h₀,hq,hM,hM',hZ,?_⟩
  intro x hx
  rw [pow_add]
  exact ScaledPair.restore (π:=π) (R:=(2:ℝ)^m) (by positivity) (he x hx)

#print axioms at_column

end Cyclic.Orders.Joint.MetricWord
end
