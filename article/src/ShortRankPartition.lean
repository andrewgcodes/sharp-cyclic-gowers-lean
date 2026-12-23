import ShortRankLabels
import DenomExactMixed

/-! §8.4. One selected set carries both the integral model and a small
label alphabet controlling differences. The cost of the labels depends
on the density parameter and not on the size of the output alphabet. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Short
open Cube Counting Denom.Exact
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {n k a b c : ℕ} {K : ℝ}

namespace Partition

theorem extract_coordinates (P : Fin k → V) {T : Finset V} (x₀ x : V) (t : ℕ)
    (h : (words b P).spans T t (x-x₀)) :
    ∃ z : Fin (1+T.card) → ℤ, (∀ i, (z i).natAbs ≤ 2) ∧
      RBox ((b+1)*t) P (x - ev (Fin.append (fun _ : Fin 1 => x₀) (enum T)) z) := by
  obtain ⟨U,hu,W,hw,he⟩ := h
  obtain ⟨z,hz,hv⟩ := (IBox.one x₀ 1).append ((total_box hu).sub (total_box hw))
  refine ⟨z,hz,?_⟩
  rw [← hv,← sub_sub]
  exact near_box he

def expense (a : ℕ) := a * 288452

set_option exponentiation.threshold 208000 in
theorem budget (a : ℕ) :
    ∃ c ≥ expense a, ∀ n b : ℕ, 2 ≤ n → b ≤ n →
      1 + metricLength a n ≤ n^c ∧ (b+1)*(64*metricLength a n) ≤ n^c ∧ (b+1)*64 ≤ n^c := by
  let l := (1+a)*208000
  let c := expense a + (l+10)
  refine ⟨c,Nat.le_add_right _ _,?_⟩
  intro n b hn hb
  have hp : 0 < n := by omega
  have h : metricLength a n ≤ n^l := by
    unfold metricLength l
    rw [pow_mul,pow_add,pow_one]
    exact Nat.pow_le_pow_left
      (Nat.mul_le_mul_left n (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _))) _
  have h₁ : 1 ≤ n^l := Nat.one_le_pow _ _ hp
  have h₂ : b+1 ≤ n^2 := by nlinarith
  have h₆ : 64 ≤ n^6 := Nat.pow_le_pow_left hn 6
  refine ⟨?_,?_,?_⟩
  · refine (Nat.add_le_add h₁ h).trans ?_
    rw [← mul_two]
    exact (Nat.mul_le_mul_left _ hn).trans ((pow_succ _ _).symm.le.trans
      (Nat.pow_le_pow_right hp (by unfold c; omega)))
  · refine (Nat.mul_le_mul h₂ (Nat.mul_le_mul h₆ h)).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right hp (by unfold c; omega)
  · refine (Nat.mul_le_mul h₂ h₆).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp (by unfold c; omega)

omit [AddCommGroup H] in
theorem label_cost (α : Type) [Fintype α] (S : H → Prop) (hk : 2 ≤ K)
    (hα : size α ≤ ((K^a)^4)^36 * size H)
    (hS : Real.exp (-(72077*Real.log ((K^a)^4))) * size H ≤ num S)
    (hc : expense a ≤ c) : size H/K^c ≤ num S ∧ size α ≤ K^c * num S := by
  have h0 : 0 < K := by linarith
  have h1 : 1 ≤ K := by linarith
  have he : Real.exp (-(72077*Real.log ((K^a)^4))) = (K^(metricLoss a))⁻¹ := by
    rw [Real.exp_neg, show (72077:ℝ) = (↑(72077:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by positivity), ← pow_mul, ← pow_mul]
    rfl
  rw [he,inv_mul_eq_div] at hS
  have hd : metricLoss a ≤ c := (Nat.mul_le_mul_left a (by decide : 288308 ≤ 288452)).trans hc
  refine ⟨(div_le_div_of_nonneg_left (size_nonneg H) (by positivity)
    (pow_le_pow_right₀ h1 hd)).trans hS,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm (num S)] at hS
  refine hα.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans ?_)
  rw [← mul_assoc,← pow_mul,← pow_mul,← pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h1 (by rw [metricLoss]; convert hc using 1; unfold expense; ring)) (num_nonneg _)

theorem mixed_energy (A : H → Prop) (f g j : H → V) (E : H × H → Prop) (P : Fin k → V)
    (hk : 2 ≤ K) (he : 1/K^a ≤ pr E)
    (h : ∀ x y, E (x,y) → A x ∧ RBox b P (f x+g y+j (0-x-y))) :
    size H^3/(K^(a+1))^4 ≤ num (((words b P).scaled 4).inQuad A f) := by
  have hk0 : 0 < K := by linarith
  have he' : 1/K^(a+1) ≤ pr E :=
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))).trans he
  rw [le_pr, size_prod, ← sq] at he'
  have hc := Balls.mixed_count (words b P) A f g j 0 E _ (by positivity) he'
    (fun x y hexy => ⟨(h x y hexy).1,near_one (h x y hexy).2⟩)
  rwa [one_div, inv_pow, inv_mul_eq_div] at hc

end Partition

open Partition

theorem mixed_partition : MixedPartition := by
  intro a
  obtain ⟨c,hcost,hbnd⟩ := Partition.budget (a+1)
  refine ⟨c,?_⟩
  intro H V _ _ _ _ n L b k K hn _ hL hk hkL hb _ A f g j E P hf he h
  have hkn := hkL.trans (pow_le_pow_right₀ (by norm_num) hL)
  obtain ⟨hn',hm,hk',hl⟩ := lift_scale (Nat.succ_pos a) hn hk hkn
  have h4 : 2 ≤ (K^(a+1))^4 := hk'.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ (by linarith : 1 ≤ K) : 1 ≤ K^(a+1)) (by decide : 1 ≤ 4))
  obtain ⟨S,x₀,T,Q,α,fin,φ,hA,hS,hQ,hT,hα,hspan,hφ⟩ :=
    from_energy _ _ _ h4 (mixed_energy A f g j E P hk he h)
  have hu := hf.trans (pow_le_pow_right₀ (by norm_num) hn')
  have hpos : 0 < (values f).card := card_pos.mpr ⟨_,value_mem f 0⟩
  have hq : Q ≤ metricLength (a+1) n :=
    Nat.cast_le (α := ℝ) |>.mp (hQ.trans (Individual.metric_length hm hk' hl hpos hu))
  obtain ⟨hsize,hlabel⟩ := label_cost α S hk hα hS hcost
  obtain ⟨hr,hv,hw⟩ := hbnd n b hn hb
  let Z := Fin.append (fun _ : Fin 1 => f x₀) (enum T)
  have hc (x : H) : ∃ z : Fin (1+T.card) → ℤ, (∀ i, (z i).natAbs ≤ 2) ∧
      (S x → RBox (n^c) P (f x - ev Z z)) := by
    by_cases hx : S x
    · have hs : (words b P).spans T (64*Q) (f x - f x₀) := by
        rw [show 64*Q = 4*(16*Q) by ring]
        exact hspan x hx
      obtain ⟨z,hz,hbox⟩ := extract_coordinates P _ _ _ hs
      exact ⟨z,hz,fun _ => hbox.mono
        ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 64 hq)).trans hv)⟩
    · exact ⟨0,fun _ => by simp,fun h' => (hx h').elim⟩
  choose z hz hres using hc
  have hbit : 2 ≤ 2^(n^c) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.one_le_pow _ _ (by omega))
  refine ⟨S,_,Z,z,α,fin,φ,hA,hsize,(Nat.add_le_add_left (hT.trans hq) 1).trans hr,
    hlabel,fun x i => (hz x i).trans hbit,hres,?_⟩
  intro x y u v hx hy hu' hv' hxy
  obtain ⟨heq,hnear⟩ := hφ x y u v hx hy hu' hv' hxy
  exact ⟨heq,(near_box (t := 64) hnear).mono hw⟩

#print axioms mixed_partition
end Cyclic.Short
end
