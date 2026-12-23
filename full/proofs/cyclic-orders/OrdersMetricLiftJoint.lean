import OrdersMetricLiftScale
import OrdersUnitsNearFourReadCost

/-! The affine map approximates the joint tuple of
slopes in the scaled metric. The actual vector-valued linear
map is retained before any evaluation on integer arguments. -/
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

section
structure Chart (X : Surface j e B F U T) (f : G →+ K) (ρ : Vec r × Vec d →+ K)
    (cover : V →+ K) (R : ℝ) (b : ℕ) where
  D : ℕ
  lo : 1 ≤ D
  hi : D ≤ 2^b
  S : ZMod p → Prop
  active : ∀ x, S x → X.domain x
  pop : eps b ≤ pr S
  h : ℕ
  Z : ZMod p → Vec h
  lift : Lifts b Z
  c : Fin B.m → V
  L : Vec h →ₗ[ℝ] (Fin B.m → V)
  A : ZMod p → Fin B.m → K
  fit : ∀ x, X.domain x → ∀ i t, t ≤ B.M i →
    Close ρ (R+R) (f (values B X.s x i t) - t • A x i)
  ok : ∀ x, S x → ∀ i, Close ρ ((9*R*2^b)/B.M i)
    (D • A x i - cover (c i + L (Z x) i))

def productMap (m : ℕ) (f : V →+ K) : (Fin m → V) →+ (Fin m → K) :=
  AddMonoidHom.mk' (fun v i => f (v i)) (by intro x y;funext i;exact map_add ..)

omit [Module ℝ V] in
lemma onto (m : ℕ) (hf : Function.Surjective cover) :
    Function.Surjective (productMap m cover) := by
  intro y
  choose x hx using fun i => hf (y i)
  exact ⟨x,funext hx⟩

#print axioms onto
end

/-! Fit all directions on a single set of rows.
Evaluating the fit at an actual axis argument cancels the
axis length in the error bound. -/
section
theorem chart (X : Surface j e B F U T) (hn : 1 ≤ n) (hA : Scale.AffineAt u b p)
    (hd : B.m*(r+d) ≤ 2^(48*u)) (hu : 4*n ≤ 48*u)
    (hr : 0 < R) (h : Rectify.Long ρ (32*R)) (hf : Carries f ρ U (e+7) R)
    (hc : Function.Surjective cover) :
    Nonempty (Chart X f ρ cover R b) := by
  obtain ⟨A,hfit,hq⟩ := X.linearize hn hr h hf
  obtain ⟨S,D,l,Z,c,L,hS,hpop,hD,hD',hZ,he⟩ :=
    hA hd _ (productMap _ cover) (onto _ hc) X.domain A (9*R)
      (by positivity) ((eps_le hu).trans hq)
  refine ⟨⟨D,hD,hD',S,hS,hpop,l,Z,hZ,c,L,A,hfit,?_⟩⟩
  intro x hx i
  exact (entrywise B.pos (by positivity)).mp (he x hx) i

theorem Chart.at_arg {X : Surface j e B F U T}
    (Q : Chart X f ρ cover R b) (hr : 0 ≤ R)
    (x : ZMod p) (hx : Q.S x) (i : Fin B.m) (t : ℕ) (ht : t ≤ B.M i) :
    Close ρ (11*R*2^b)
      (Q.D • f (values B X.s x i t) - cover (t • (Q.c i + Q.L (Q.Z x) i))) := by
  have h₁ := (Q.fit x (Q.active x hx) i t ht).nsmul Q.D
  have h₂ := (Q.ok x hx i).nsmul t
  rw [smul_sub,smul_comm Q.D t] at h₁
  rw [smul_sub,← map_nsmul] at h₂
  have hh := h₁.add h₂
  rw [sub_add_sub_cancel] at hh
  apply hh.mono
  have hd : (Q.D:ℝ) ≤ 2^b := by exact_mod_cast Q.hi
  have hm : 0 < (B.M i:ℝ) := Nat.cast_pos.mpr (B.pos i)
  have h₃ : (t:ℝ)*(9*R*2^b/B.M i) ≤ 9*R*2^b := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity : 0 ≤ 9*R*2^b/(B.M i:ℝ))).trans_eq
    field_simp
  nlinarith only [h₃,mul_le_mul_of_nonneg_right hd hr]

#print axioms chart
#print axioms Chart.at_arg
end

end Cyclic.Orders.Joint.MetricWord
end
