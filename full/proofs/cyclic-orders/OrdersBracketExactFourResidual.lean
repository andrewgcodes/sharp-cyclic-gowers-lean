import OrdersBracketExactFourRound
import OrdersRectExactFourForms

/-! Evaluate the rounded form on the long coordinates by linear
substitution. Its size depends only on the number and range of those
coordinates, irrespective of the heights of the original test. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d m n A B C t : ℕ}

namespace Rechart
open ShortGrid
variable {r' s' : ℕ} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Z' : ZMod p → Vec r'} {Y' : ZMod p → Vec s'} {S : ZMod p × ZMod p → Prop}

def addScaled (F G : BiAffine r s) (q : ℝ) : BiAffine r s :=
  ⟨F.const + q * G.const,F.left + q • G.left,
    F.right + q • G.right,F.bil + q • G.bil⟩

lemma eval_addScaled (F G : BiAffine r s) (q : ℝ) (x : Vec r) (y : Vec s) :
    (addScaled F G q).eval x y = F.eval x y + q * G.eval x y := by
  simp only [BiAffine.eval,addScaled,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

def budget (m n : ℕ) := (2:ℝ)^(m+9*n)

theorem residual (X : Chart m n (rows S) Z Z') (Yc : Chart m n (cols S) Y Y')
    {F : BiAffine r s} (hf : LocalIntegral m S Z Y F) :
    ∃ P : BiAffine r' s', (∀ a x, |P.eval (Z' a) (Y' x)| ≤
      (1+(r':ℝ)*budget m n)*(1+(s':ℝ)*budget m n)) ∧
      ∀ a x, S (a,x) →
        Integral (((X.q*Yc.q:ℕ):ℝ)*F.eval (Z a) (Y x) - P.eval (Z' a) (Y' x)) := by
  let q := X.q*Yc.q
  let R := rounded q F X.b Yc.b
  refine ⟨Axis.pull R X.T Yc.T,fun a x => ?_,fun a x h => ?_⟩
  · rw [Axis.eval_pull]
    exact round_bound q F X.b Yc.b (fun i => by rw [X.read]; exact X.bound _ i)
      (fun i => by rw [Yc.read]; exact Yc.bound _ i)
  rw [Axis.eval_pull,show X.T (Z' a) = _ from funext (X.read a),
    show Yc.T (Y' x) = _ from funext (Yc.read x)]
  have hz := remove hf ⟨x,h⟩ ⟨a,h⟩ (X.small a) (Yc.small x)
  have hr := round_integral q F X.b Yc.b (X.z a) (Yc.z x)
  rw [mul_sub] at hz
  unfold q at hr
  have hall := hz.add hr
  rwa [sub_add_sub_cancel] at hall

lemma final_error {q : ℕ} {L : ℝ} (hL : 2 ≤ L) (hq : (q:ℝ) ≤ L)
    (hd : (d:ℝ) ≤ L) (hr : (r:ℝ) ≤ L) (hs : (s:ℝ) ≤ L)
    {z : ℤ} {a b : ℝ} {x y : Vec d}
    (hx : ∀ i, |x i| ≤ L) (hy : ∀ i, |y i| ≤ L)
    (ha : |a| ≤ L) (hb : |b| ≤ (1+(r:ℝ)*L)*(1+(s:ℝ)*L))
    (he : (q:ℝ)*(∑ i, x i * y i) = b + q*a + z) :
    (z.natAbs:ℝ) ≤ L^7 := by
  have hp : 0 ≤ L := by linarith
  have h₁ : |(q:ℝ)*(∑ i, x i * y i)| ≤ L^4 := by
    rw [abs_mul,Nat.abs_cast]
    refine (mul_le_mul hq (sum_bound hx hy) (abs_nonneg _) hp).trans ?_
    calc
      _ ≤ L*(L*(L*L)) := by gcongr
      _ = L^4 := by ring
  have h₂ : |(q:ℝ)*a| ≤ L^4 := by
    rw [abs_mul,Nat.abs_cast]
    rw [show L^4 = (L*L)^2 by ring]
    exact (mul_le_mul hq ha (abs_nonneg _) hp).trans
      (le_self_pow₀ (by nlinarith) (by decide))
  have h₃ : |b| ≤ 4*L^4 := by
    have hf (u : ℝ) (hu : u ≤ L) : 1 + u*L ≤ 2*(L*L) := by nlinarith
    exact hb.trans ((mul_le_mul (hf _ hr) (hf _ hs) (by positivity) (by positivity)).trans_eq
      (by ring))
  have h₄ : 6*L^4 ≤ L^7 := by
    rw [show L^7 = L^3*L^4 by ring]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (6:ℝ) ≤ 2^3).trans
      (pow_le_pow_left₀ (by norm_num) hL 3)) (by positivity)
  have h₅ : (z.natAbs:ℝ) = |(z:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [h₅,abs_le]
  constructor <;> linarith only [he,abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,h₄]

#print axioms residual
#print axioms final_error
end Rechart
end Cyclic.Orders.NearFour.Exact
end
