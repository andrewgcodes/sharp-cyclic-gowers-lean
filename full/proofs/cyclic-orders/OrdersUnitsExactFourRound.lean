import OrdersUnitsExactFourLong
import OrdersUnitsExactFourPrimitive

/-! Every long coordinate is tiny on the ambient grid scale.
Extend it integrally without changing its values on the real kernel.
On the common nullspace, rounding only moves short directions. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.KernelGrid.System
open Module Finset
open Coord (integral)
open scoped Classical
set_option autoImplicit false
variable {r h d : ℕ} {B : Vec r →ₗ[ℝ] Vec h} {K : ℝ} (T : System B d K)

lemma long_small (hk : 0 < K) {n : ℕ} {i : Fin d} (hi : i ∈ T.long n) (x : Vec r) :
    |T.dual x i| ≤ ‖x‖ := by
  have hs : K < ‖T.primal i‖ :=
    lt_of_le_of_lt (le_mul_of_one_le_right hk.le (one_le_pow₀ (by norm_num)))
      ((T.mem_long _ _).mp hi)
  apply le_of_mul_le_mul_right _ (hk.trans hs)
  exact (T.control i x).trans ((mul_le_mul_of_nonneg_right hs.le (norm_nonneg x)).trans_eq
    (mul_comm _ _))

def rounded (x : Vec r) : Vec r := ∑ i, ⌊T.dual x i⌋ • T.primal i

lemma rounded_mem (x : Vec r) : T.rounded x ∈ lattice B :=
  Submodule.sum_mem _ fun i _ => (lattice B).smul_mem _ (T.grid i)

lemma dual_rounded (x : Vec r) (i : Fin d) : T.dual (T.rounded x) i = ⌊T.dual x i⌋ := by
  rw [rounded,map_sum,Finset.sum_apply]
  simp only [map_zsmul,Pi.smul_apply,T.basis]
  simp [zsmul_eq_mul]

lemma round_bound (hk : 0 < K) {n : ℕ} {x : Vec r} (hx : B x = 0)
    (hv : ∀ i ∈ T.long n, T.dual x i = 0) :
    ‖x - T.rounded x‖ ≤ d * (K * (2:ℝ)^n) := by
  have he : x - T.rounded x = ∑ i, Int.fract (T.dual x i) • T.primal i := by
    conv_lhs => lhs; rw [T.decomp x hx]
    rw [rounded,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ,← sub_smul]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => K * (2:ℝ)^n) ?_).trans_eq ?_)
  · intro i _
    by_cases hi : i ∈ T.long n
    · rw [hv i hi,Int.fract_zero,zero_smul,norm_zero]
      positivity
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans
      (le_of_not_gt (mt (T.mem_long _ _).mpr hi))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem extend (hk : 0 < K) (n : ℕ) (hint : ∀ x, integral x → integral (B x))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖B x‖ ≤ M*‖x‖) :
    ∃ b : Vec r →ₗ[ℝ] Vec (T.long n).card,
      (∀ x, integral x → integral (b x)) ∧
      (∀ x, ‖b x‖ ≤ (1+h*M)*‖x‖) ∧
      (∀ x, B x = 0 → (b x = 0 ↔ ∀ i ∈ T.long n, T.dual x i = 0)) := by
  let e := (T.long n).equivFin.symm
  choose f hf hm he using fun i : Fin (T.long n).card =>
    short_extension B hint hb ((LinearMap.proj (e i).val).comp T.dual)
      (fun x hx => T.whole x hx _) (T.long_small hk (e i).property)
  refine ⟨LinearMap.pi f,fun x hx i => hf i x hx,?_,?_⟩
  · intro x
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    exact fun i => (Real.norm_eq_abs _).le.trans (hm i x)
  intro x hx
  constructor
  · intro hh i hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have hh' : f j x = 0 := congrFun hh j
    rw [he j x hx,LinearMap.comp_apply,LinearMap.proj_apply,hj] at hh'
    exact hh'
  intro hh
  funext i
  exact (he i x hx).trans (hh _ (e i).property)

include T in
theorem cut (hk : 0 < K) (n a : ℕ) (hint : ∀ x, integral x → integral (B x))
    (hb : ∀ x, ‖B x‖ ≤ (2:ℝ)^a*‖x‖) :
    ∃ u : ℕ, n*u ≤ (a+2)*r ∧ ∃ b : Vec r →ₗ[ℝ] Vec u,
      (∀ x, integral x → integral (b x)) ∧
      (∀ x, ‖b x‖ ≤ (1+h*(2:ℝ)^a)*‖x‖) ∧
      (∀ x, B x = 0 → b x = 0 → ∃ z : Vec r, integral z ∧ B z = 0 ∧ b z = 0 ∧
        ‖x-z‖ ≤ d * (K * (2:ℝ)^n)) := by
  obtain ⟨b,hi,hn,he⟩ := T.extend hk n hint (by positivity) hb
  refine ⟨_,T.long_count hk.le n a hint hb,b,hi,hn,?_⟩
  intro x hx hu
  have hv := (he _ hx).mp hu
  have hm := T.rounded_mem x
  refine ⟨_,hm.1,hm.2,(he _ hm.2).mpr ?_,T.round_bound hk hx hv⟩
  intro i hi
  rw [T.dual_rounded,hv i hi,Int.floor_zero,Int.cast_zero]

#print axioms extend
#print axioms cut
end Cyclic.Orders.NearFour.Exact.KernelGrid.System
end
