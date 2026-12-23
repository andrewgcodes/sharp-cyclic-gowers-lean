import OrdersMetricPairOn

/-! The bound for the restored value pays for one
term per axis, the cost of reinstating the periods, and the
single column correction. -/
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


lemma radius_bound {h : ℕ} (hs : r+d ≤ 2^h) (hm : m ≤ 2^h)
    (he : e ≤ h) (hb : b ≤ h) : radius r d m e b ≤ 2^(3*h+13) := by
  have hr : (r:ℝ)+d ≤ 2^h := by exact_mod_cast hs
  have hm' : (m:ℝ) ≤ 2^h := by exact_mod_cast hm
  have hp : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (2:ℝ)^h*2^(h+7) + 2^h*(11*2^(h+7)*2^h) + 2^h*(32*2^(h+7)) := by
      unfold radius
      gcongr <;> norm_num
    _ ≤ (2:ℝ)^(3*h+13) := by
      rw [pow_add _ h,pow_add _ (3*h),mul_comm 3 h,pow_mul]
      have h₁ := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 2^h)
      have h₂ := mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (2^h)^2)
      nlinarith only [h₁,h₂,show (0:ℝ) ≤ 2^h by positivity]

lemma total_bound {h x D M : ℕ} (hs : r+d ≤ 2^h) (hm : m ≤ 2^h) (he : e ≤ h)
    (hb : b ≤ h) (hx : x ≤ 2*h) (hD : D ≤ 2^(3*h)) (hM : M ≤ 2^h) :
    M*radius r d m e b + (D:ℝ)*2^x ≤ 2^(5*h+14) := by
  have hp : (M:ℝ) ≤ 2^h := by exact_mod_cast hM
  have hq : (D:ℝ) ≤ 2^(3*h) := by exact_mod_cast hD
  have hR := radius_bound hs hm he hb
  have h₁ : (M:ℝ)*radius r d m e b ≤ 2^(5*h+13) :=
    (mul_le_mul hp hR (by unfold radius;positivity) (by positivity)).trans
      (by rw [← pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega))
  have h₂ : (D:ℝ)*2^x ≤ 2^(5*h+13) :=
    (mul_le_mul_of_nonneg_right hq (by positivity : (0:ℝ) ≤ 2^x)).trans
      (by rw [← pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega))
  exact (add_le_add h₁ h₂).trans_eq (by rw [← mul_two,←pow_succ])

#print axioms radius_bound
#print axioms total_bound

end Cyclic.Orders.Joint.MetricWord
end
