import OrdersOrderedFlagDigits
import OrdersFibreExactFour
import U3Partners

/-! The same positive kernel controls prediction and the fourth moment.
Only the frequency box witnesses are charged for the lower bound. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m k n r b a c : ℕ}

namespace Digit
open U3.Predict
open Gowers (chi autocorrR spectrum_nonneg)
open scoped Pointwise

variable [NeZero p] {γ : Fin k → ZMod p} {w : ZMod p → ℝ}

theorem pairing (E : Finset (ZMod p)) (a : ZMod p → ℝ)
    (h : ∀ ξ, (𝔼 x, (w x:ℂ)*chi ξ x) = (a ξ:ℂ)) :
    (𝔼 x, w x * autocorrR (ind E) x) = ∑ ξ, power E ξ * a ξ := by
  have expand (x) : (autocorrR (ind E) x:ℂ) = ∑ ξ, (power E ξ:ℂ)*chi ξ x := by
    rw [Gowers.autocorrR_cast,Gowers.autocorr_expansion]
    rfl
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_expect,Complex.ofReal_mul,Complex.ofReal_sum,expand,
    mul_sum,expect_sum_comm]
  refine sum_congr rfl fun ξ _ => ?_
  rw [← h,mul_expect]
  exact expect_congr rfl (fun _ _ => mul_left_comm ..)

theorem mass_lower {E T : Finset (ZMod p)} (hw : Kernel γ b n w)
    (ht : ∀ ξ ∈ T, NearFour.Exact.InBox γ b ξ) :
    weight E T / 2 ≤ mass E * (𝔼 x, if x ∈ E-E then w x else 0) := by
  choose a ha he using hw.fourier
  have h₁ : weight E T / 2 ≤ ∑ ξ, power E ξ * a ξ := by
    rw [weight,sum_div]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun i _ _ => mul_nonneg (spectrum_nonneg _ _) (ha i)))
    intro i hi
    have hh := hw.high i (ht i hi)
    rw [he,Complex.ofReal_re] at hh
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hh (spectrum_nonneg _ _)
  rw [← pairing _ _ he] at h₁
  apply h₁.trans
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  apply (mul_le_mul_of_nonneg_left (ac_le E x) (hw.pos x).le).trans_eq
  simp only [ind]
  split <;> ring

theorem shift_lower {E T : Finset (ZMod p)} (hE : E.Nonempty)
    (hw : Kernel γ b n w) (ht : ∀ ξ ∈ T, NearFour.Exact.InBox γ b ξ)
    (hh : mass E ≤ 2^a * weight E T) :
    eps (a+1) ≤ 𝔼 x, if x ∈ E-E then w x else 0 := by
  have h := mass_lower (E := E) hw ht
  rw [eps,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mass_pos hE)
  rw [mul_one,pow_succ]
  refine hh.trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^a)]

def sharedCost (b : ℕ) := 25*(b+1) + retain 4 b + 22

theorem shared :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {m : ℕ} (u : ZMod p → Sharp.Z m),
      Regular (4*n) u → Cube.len (univ.image u) ≤ 2^(4*n^2) →
      ∃ (k : ℕ) (γ : Fin k → ZMod p) (w : ZMod p → ℝ) (R : Finset (Sharp.Z m))
        (E : Finset (ZMod p)) (j : ℕ), k ≤ C*n ∧ Kernel γ j (C*n) w ∧
        R.Nonempty ∧ R.card ≤ 2^(C*n) ∧
        (∀ x y, x-y ∈ E-E → u x - u y ∈ R) ∧
        eps (C*n) ≤ 𝔼 x, if x ∈ E-E then w x else 0 := by
  obtain ⟨b,θ,h⟩ := obtain_selection (U3.Denom.frequency_theorem U3.Lifts.frequency_stage) (freqCost 4)
  refine ⟨sharedCost b,by unfold sharedCost; omega,fun n hn => ⟨θ n+1,?_⟩⟩
  intro p hp ht m u hu hs
  have hD : (p:ℝ) / 2^(4*n) ≤ Cube.len (univ : Finset (ZMod p)) := by
    rw [Cube.len,card_univ,ZMod.card]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hq : Cube.len (graph univ u + graph univ u) ≤ 2^(4*n) * Cube.len (univ : Finset (ZMod p)) :=
    GraphLift.changeDec univ (fun x => (x,u x)) _ _ _ (GraphLift.regular_len hu)
  obtain ⟨E,hE,hm,hd,hR,huse⟩ := useful_shifts univ_nonempty hq
  obtain ⟨d,hdb,γ,T,hT,hw⟩ := selected h hn (Fact.out : Nat.Prime p) ht hE
    (fibre_density hD hs hm) hd
  let j := (b+1)*n
  have hj : 2 ≤ j := hn.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hdj : d ≤ j := hdb.trans (Nat.mul_le_mul_right _ (Nat.le_succ b))
  let w := ProductKernel.kernel γ j
  have hk : Kernel γ j (25*j) w := ProductKernel.good_kernel hj (hdj.trans Nat.lt_two_pow_self.le) γ
  have hbudget : 25*j ≤ sharedCost b*n := by
    unfold j sharedCost
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right n (by omega)
  have he : eps (retain 4 b*n+1) ≤ 𝔼 x, if x ∈ E-E then w x else 0 := by
    refine shift_lower hE hk ?_ hw
    intro ξ hξ
    obtain ⟨z,hz,hz'⟩ := hT _ hξ
    exact ⟨z,fun i => (hz i).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_succ b))),hz'⟩
  refine ⟨d,γ,w,useful univ u,E,j,hdj.trans ((Nat.le_mul_of_pos_left _ (by decide :
    0 < 25)).trans hbudget),hk.enlarge hbudget,?_,?_,fun x y =>
    huse _ (mem_univ x) _ (mem_univ y),(eps_le ?_).trans he⟩
  · obtain ⟨x,hx⟩ := hE
    exact ⟨_,huse x (mem_univ _) x (mem_univ _) (sub_mem_sub hx hx)⟩
  · rw [← GraphLift.len_card_iff]
    rw [← pow_mul] at hR
    apply hR.trans
    apply pow_le_pow_right₀ (by norm_num)
    unfold sharedCost
    rw [add_mul]
    omega
  · unfold sharedCost
    rw [add_mul,add_mul]
    omega

end Digit
end Cyclic.Orders.Flag
end
