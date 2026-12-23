import OrdersOrderedExactFourResolveFirst

/-! The residual from the first axis is bounded on all tests at once.
Its column rank is bounded by the original column rank plus the size of
the new left lift, since the correction is affine in that lift. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Axis
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

namespace BothAxes
variable {p r s d t A C E r₁ s₁ r₂ s₂ m n : ℕ} {I : Type}

def rev (D : Domain p) : Domain p := fun w => D (w.2,w.1)

theorem rev_rev (D : Domain p) : rev (rev D) = D := rfl

theorem rev_pr [NeZero p] (D : Domain p) : pr (rev D) = pr D :=
  Ordered.pr_bij (Equiv.prodComm _ _) D

def turn (P : BiAffine r s) : BiAffine s r :=
  ⟨P.const,P.right,P.left,P.bil.flip⟩

theorem turn_eval (P : BiAffine r s) (x : Vec r) (y : Vec s) :
    (turn P).eval y x = P.eval x y := by
  simp only [turn,BiAffine.eval,LinearMap.flip_apply]
  abel

def stage (A C : ℕ) := A+C+2

lemma three {a b c : ℝ} (ht : 2 ≤ t)
    (ha : |a| ≤ (2:ℝ)^(A*t^9)) (hb : |b| ≤ (2:ℝ)^(A*t^9))
    (hc : |c| ≤ (2:ℝ)^(C*t^9)) : |a-b-c| ≤ (2:ℝ)^(stage A C*t^9) := by
  have h := Nat.one_le_pow 9 t (by omega)
  have he : (A+C)*t^9 + 2 ≤ stage A C*t^9 := by unfold stage;rw [add_mul (A+C)];omega
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)
  have h1 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.mul_le_mul_right (t^9) (Nat.le_add_right A C))
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.mul_le_mul_right (t^9) (Nat.le_add_left C A))
  rw [pow_add (2:ℝ) _ 2]
  linarith only [ha,hb,hc,h1,h2,abs_sub a b,abs_sub (a-b) c,abs_nonneg a]

def residual (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : I → BiAffine r s)
    (f : ZMod p → ZMod p → I → ℝ) (i₀ : I) (x a : ZMod p) (i : I) :=
  f a x i - f a x i₀ - value Z Y U a x i

def shift (i₀ : Test t d) : Vec d →ₗ[ℝ] (Test t d → ℝ) :=
  combine t d - LinearMap.pi (fun _ => (LinearMap.proj i₀).comp (combine t d))

theorem rank_residual {D : Domain p} {f : ZMod p → ZMod p → Vec d}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {U : Test t d → BiAffine r s}
    (i₀ : Test t d) (x : ZMod p)
    (hr : LineRank m (fun a => D (a,x)) (fun a => f a x))
    (h : m+r ≤ n) :
    Rank n (fun a => rev D (x,a)) (residual Z Y U (applyTests t f) i₀ x) := by
  obtain ⟨k,hk,M,c,hc⟩ := rank_difference (rank_map hr le_rfl (shift i₀))
    (rank_coord (Z := Z) U (Y x))
  exact ⟨k,hk.trans h,M,c,hc⟩

variable [NeZero p] {D D₁ D₂ : Domain p}
  {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Z₁ : ZMod p → Vec r₁} {Y₁ : ZMod p → Vec s₁}
  {Z₂ : ZMod p → Vec r₂} {Y₂ : ZMod p → Vec s₂}
  {Q : I → BiAffine r s} {P P₁ P₂ : Finset I} {i₀ i₁ : I}
  {B U : I → BiAffine r₁ s₁} {B₂ U₂ : I → BiAffine s₂ r₂}

theorem second_input {f : ZMod p → ZMod p → I → ℝ} (ht : 2 ≤ t)
    (hf : Input A t D Z Y Q f)
    (ho : Output C t D Z Y Q P D₁ Z₁ Y₁ P₁ i₀ B U)
    (hr : ∀ x, Rank (stage A C * t^8) (fun a => rev D₁ (x,a)) (residual Z₁ Y₁ U f i₀ x)) :
    Input (stage A C) t (rev D₁) Y₁ Z₁ (fun i => turn (B i)) (residual Z₁ Y₁ U f i₀) := by
  have hh := Nat.mul_le_mul_right (t^8) (show C ≤ stage A C by unfold stage;omega)
  refine ⟨by rw [rev_pr]; exact (eps_le hh).trans ho.density,
    lifts_le ho.right hh,lifts_le ho.left hh,ho.linear,hr,?_,?_⟩
  · intro x a h i
    have hd : D (a,x) := ho.subset _ h
    exact three ht (hf.bound a x hd i) (hf.bound a x hd i₀) (ho.bound a ⟨x,h⟩ x i)
  intro x a h i
  have hd : D (a,x) := ho.subset _ h
  have he := whole_sub (hf.congr a x hd i) (hf.congr a x hd i₀)
  have hw : value Y₁ Z₁ (fun i => turn (B i)) x a i = value Z₁ Y₁ B a x i :=
    turn_eval _ _ _
  rw [residual,hw,ho.equation,sub_sub_sub_cancel_right,sub_sub_sub_comm]
  exact he

theorem second_tests {q : Fin d → BiAffine r s} {f : ZMod p → ZMod p → Vec d}
    {P₁ : Finset (Test t d)} {i₀ : Test t d} {B U : Test t d → BiAffine r₁ s₁}
    (ht : 2 ≤ t) (hf : Normal A t D Z Y q f)
    (ho : Output C t D Z Y (forms q) univ D₁ Z₁ Y₁ P₁ i₀ B U) :
    Input (stage (firstCost A) C) t (rev D₁) Y₁ Z₁ (fun i => turn (B i))
      (residual Z₁ Y₁ U (applyTests t f) i₀) := by
  refine second_input ht (first hf) ho (fun x => rank_residual (D := D₁)
    (m := A*t^8) i₀ x ?_ ?_)
  · obtain ⟨k,hk,M,c,h⟩ := hf.cols x
    exact ⟨k,hk,M,c,fun a h' => h a (ho.subset _ h')⟩
  · have h := ho.left.size
    apply le_trans (Nat.add_le_add_left h _)
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold stage firstCost;omega)

end BothAxes
end Cyclic.Orders.NearFour.Exact
end
