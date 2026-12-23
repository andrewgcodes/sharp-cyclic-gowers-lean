import OrdersMetricRestorePair

/-! Use the same multiplier on the hidden vector
as on the main term. Only the displayed approximation errors
are multiplied, never by a coefficient of a real readout. -/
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
variable {π : Vec r →+ G} {g : V →+ G} {Q H : ℝ} {M D : ℕ}

section
theorem combine {x y : G} {v : V × Vec d} {w : Vec d} {W : Vec d →ₗ[ℝ] V} {c : V}
    (hw : ‖w‖ ≤ H) (hi : ∀ i, ∃ a : ℤ, w i + v.2 i = a)
    (h : Close π H (D • (x-y) - g (v.1 + W v.2 + W w)))
    (hy : Close π Q (M • y - g c)) :
    ∃ z : Vec d, ‖z‖ ≤ M*H ∧ (∀ i, ∃ a : ℤ, z i - (-(M • v.2)) i = a) ∧
      Close π (M*H+D*Q) ((M*D) • x - g (M • (v.1 + W v.2) + D • c + W z)) := by
  refine ⟨M • w,(norm_nsmul_le ..).trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)),?_,?_⟩
  · intro i
    obtain ⟨a,ha⟩ := hi i
    refine ⟨M*a,?_⟩
    rw [Pi.neg_apply,sub_neg_eq_add,Pi.smul_apply,Pi.smul_apply,← smul_add,ha,nsmul_eq_mul]
    push_cast
    rfl
  have hh := (h.nsmul M).add (hy.nsmul D)
  simp only [smul_sub,smul_add,map_add,map_nsmul,mul_smul] at hh ⊢
  rw [smul_comm D M] at hh
  convert hh using 1
  abel

#print axioms combine
end

/-! Use one vector-valued separately affine formula
on the real cover, with the original scalar type available
on every real linear projection. -/
section
structure BiForm (V : Type) [AddCommGroup V] [Module ℝ V] (m n : ℕ) where
  const : V
  left : Vec m →ₗ[ℝ] V
  right : Vec n →ₗ[ℝ] V
  bil : Vec m →ₗ[ℝ] Vec n →ₗ[ℝ] V

def BiForm.eval (P : BiForm V m n) (x : Vec m) (y : Vec n) :=
  P.const + P.left x + P.right y + P.bil x y

def BiForm.observe {W : Type} [AddCommGroup W] [Module ℝ W] (P : BiForm V m n)
    (g : V →ₗ[ℝ] W) : BiForm W m n where
  const := g P.const
  left := g.comp P.left
  right := g.comp P.right
  bil := LinearMap.mk₂ ℝ (fun x y => g (P.bil x y))
    (by intros;simp) (by intros;simp) (by intros;simp) (by intros;simp)

lemma BiForm.observe_eval {W : Type} [AddCommGroup W] [Module ℝ W] (P : BiForm V m n)
    (g : V →ₗ[ℝ] W) (x y) :
    (P.observe g).eval x y = g (P.eval x y) := by
  simp only [BiForm.eval,BiForm.observe,LinearMap.comp_apply,map_add]
  rfl

def BiForm.scalar (P : BiForm V m n) (g : V →ₗ[ℝ] ℝ) : NearFour.BiAffine m n :=
  let Q := P.observe g
  ⟨Q.const,Q.left,Q.right,Q.bil⟩

lemma BiForm.scalar_eval (P : BiForm V m n) (g : V →ₗ[ℝ] ℝ) (x y) :
    (P.scalar g).eval x y = g (P.eval x y) :=
  P.observe_eval g x y

#print axioms BiForm.scalar_eval
end

end Cyclic.Orders.Joint.MetricWord
end
