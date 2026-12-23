import OrdersPartnersFlagDefs

noncomputable section
namespace Cyclic.Orders.Flag.Digits
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (Z Grid eps)
open NearFour (Regular defect)
open scoped Pointwise
variable {p m M B n : ℕ} {ι : Type} [Fintype ι]

variable [NeZero M]

def pulse (ℓ : Z m →+ ℝ) (v : Z m) (θ : Grid M m) :=
  Sharp.phase v θ * e (ℓ v)

lemma pulse_sub (ℓ : Z m →+ ℝ) (v u : Z m) (θ : Grid M m) :
    conj (pulse ℓ u θ) * pulse ℓ v θ = pulse ℓ (v-u) θ := by
  unfold pulse
  rw [Sharp.phase_sub_left,map_sub,map_mul,sub_eq_add_neg,NearFour.phase_sum,e_neg]
  ring

lemma orth (ℓ : Z m →+ ℝ) (hM : 4*B < M)
    {u v : Z m} (hu : ∀ j, (u j).natAbs ≤ 2*B) (hv : ∀ j, (v j).natAbs ≤ 2*B) :
    (𝔼 θ : Grid M m, pulse ℓ u θ * conj (pulse ℓ v θ)) =
      if u=v then (1:ℂ) else 0 := by
  have h (i) : ((u-v) i).natAbs < M :=
    (Int.natAbs_sub_le _ _).trans_lt (by have := hu i; have := hv i; omega)
  simp_rw [mul_comm (pulse ℓ u _),pulse_sub]
  rw [show (fun θ : Grid M m => pulse ℓ (u-v) θ) =
      (fun θ => Sharp.phase (u-v) θ * e (ℓ (u-v))) from rfl]
  rw [← expect_mul,phase_orth h]
  by_cases he : u=v
  · simp [he,e]
  simp [sub_eq_zero,he]

def probe (ℓ : Z m →+ ℝ) (D : Finset (Z m)) (θ : Grid M m) :=
  ∑ u ∈ D, pulse ℓ u θ

lemma probe_eval (ℓ : Z m →+ ℝ) (hM : 4*B < M)
    {D : Finset (Z m)} (hD : ∀ v ∈ D, ∀ j, (v j).natAbs ≤ 2*B)
    {u : Z m} (hu : ∀ j, (u j).natAbs ≤ 2*B) :
    (𝔼 θ : Grid M m, pulse ℓ u θ * conj (probe ℓ D θ)) =
      if u ∈ D then (1:ℂ) else 0 := by
  simp only [probe,map_sum,mul_sum,expect_sum_comm]
  exact (sum_congr rfl (fun v hv => orth ℓ hM hu (hD v hv))).trans (by simp)

lemma probe_norm (ℓ : Z m →+ ℝ) (hM : 4*B < M)
    {D : Finset (Z m)} (hD : ∀ v ∈ D, ∀ j, (v j).natAbs ≤ 2*B) :
    (𝔼 θ : Grid M m, ‖probe ℓ D θ‖^2) = (D.card:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_expect]
  simp only [Fourier.norm_square,Complex.ofReal_natCast]
  conv_lhs =>
    arg 2
    ext θ
    lhs
    unfold probe
  simp only [sum_mul,expect_sum_comm]
  apply Eq.trans (sum_congr rfl fun v hv => (probe_eval ℓ hM hD (hD v hv)).trans (if_pos hv))
  simp

def signal (v : ι → Z m) (a : ι → ℝ) (ℓ : Z m →+ ℝ) (θ : Grid M m) :=
  ∑ i, (a i:ℂ) * pulse ℓ (v i) θ

lemma hit_pair (ℓ : Z m →+ ℝ) (hM : 4*B < M)
    {D : Finset (Z m)} (hD : ∀ v ∈ D, ∀ j, (v j).natAbs ≤ 2*B)
    {u v : ι → Z m} (hu : ∀ i j, (u i j).natAbs ≤ B) (hv : ∀ i j, (v i j).natAbs ≤ B)
    (a b : ι → ℝ) :
    (𝔼 θ : Grid M m, conj (signal u a ℓ θ) * signal v b ℓ θ * conj (probe ℓ D θ)).re =
      ∑ i, ∑ j, if v j-u i ∈ D then a i*b j else 0 := by
  have pair (i j : ι) :
      (𝔼 θ : Grid M m, (conj ((a i:ℂ)*pulse ℓ (u i) θ) *
        ((b j:ℂ)*pulse ℓ (v j) θ)) * conj (probe ℓ D θ)).re =
        if v j-u i ∈ D then a i*b j else 0 := by
    have hs (k) : ((v j-u i) k).natAbs ≤ 2*B :=
      (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (hv _ _) (hu _ _)).trans_eq (two_mul _).symm)
    simp only [map_mul,Complex.conj_ofReal,mul_mul_mul_comm (a i:ℂ) _ (b j:ℂ),pulse_sub]
    simp only [mul_assoc ((a i:ℂ)*(b j:ℂ)),← mul_expect]
    rw [probe_eval ℓ hM hD hs]
    split <;> simp
  simp only [signal,map_sum,sum_mul,mul_sum,expect_sum_comm,Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => pair i j

#print axioms probe_norm
#print axioms hit_pair

end Cyclic.Orders.Flag.Digits
end
