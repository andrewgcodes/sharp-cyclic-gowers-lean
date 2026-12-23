import OrdersCoordFlagRate
import OrdersUnitsFlag
import OrdersPeel

/-! Projected primitive for the single-graph restart. The large rank
bound is used only for reduction and integral rounding. The projected
basis has rank at most the active size plus the number of extra rows. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Module NearFour
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

private lemma scale_mono {a b : ℕ} (n : ℕ) (h : a ≤ b) : (2:ℝ)^(a*n) ≤ 2^(b*n) :=
  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private lemma mask_cost {n A a c : ℕ} (hn : 1 ≤ n) (hc : 1+a+A ≤ c) :
    2*(2:ℝ)^(a*n)/eps (A*n) ≤ 2^(c*n) := by
  rw [eps,div_div_eq_mul_div,div_one,← pow_succ',← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h := Nat.mul_le_mul_right n hc
  rw [add_mul,add_mul,one_mul] at h
  omega

theorem project (r : ℕ) (hr : 2 ≤ r) : Project r := by
  intro A hA
  obtain ⟨a,_,hfull⟩ := Project.frames (r+1) (A+A) (by omega)
  let budget := A+A+(1+a+A)
  obtain ⟨b,_,hcut⟩ := projectionCut r hr budget (by unfold budget; omega)
  obtain ⟨c,_,hproj⟩ := Project.frames 2 (A+b) (by omega)
  let J := A+A+a+b+c+2
  refine ⟨10*J,by unfold J; omega,?_⟩
  intro t ht p m d inst hm hd γ χ _
  have hn : 2 ≤ t^2 := ht.trans (Nat.le_self_pow (by decide) t)
  have hscale : t^2 ≤ t^(r+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsize : m+d ≤ (A+A)*t^(r+1) := by
    rw [add_mul]
    exact Nat.add_le_add (hm.trans (Nat.mul_le_mul_left A hscale)) hd
  have hrank : finrank ℝ (Submodule.span ℝ
      (Exact.Grid.lattice γ χ : Set (Exact.Grid.Space m d))) ≤ m+d :=
    (Submodule.finrank_le _).trans_eq (by simp [Exact.Grid.Space,Vec])
  obtain ⟨h,hh,⟨F⟩⟩ := hfull t ht (Exact.Grid.lattice γ χ)
    (Exact.Grid.finite γ χ) hrank hsize
  let W := eps (A*t^2)
  have hW : 0 < W := eps_pos _
  have hhalf : W < 1/2 :=
    (eps_le (hn.trans (Nat.le_mul_of_pos_left _ hA))).trans_lt (by norm_num [eps])
  let B := (F.omitLong W).comp (LinearMap.inr ℝ (Vec m) (Vec d))
  have hi (v) (hv : Coord.integral v) : Coord.integral (B v) :=
    F.omitLong_int W (Exact.Grid.int_mem Coord.integral_zero hv)
  have hbound (v) : ‖B v‖ ≤ (2:ℝ)^(budget*t^2)*‖v‖ := by
    have hu := mask_cost (n := t^2) (a := a) (A := A) (c := budget)
      (by omega) (by unfold budget; omega)
    apply (F.omitLong_bound (by positivity) hW (0,v)).trans
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg v)
  obtain ⟨u,hu,f,hf,hf',hround⟩ := hcut t ht
    (hd.trans (Nat.mul_le_mul_right _ (by unfold budget; omega)))
    ((hh.trans hsize).trans (Nat.mul_le_mul_right _ (by unfold budget; omega)))
    B hi hbound
  let X : Exact.Grid.Cut m d h u ((2:ℝ)^(b*t^(r+1))) := ⟨F.omitLong W,f,hround⟩
  have hm' : m+u ≤ (A+b)*t^2 := by rw [add_mul]; exact Nat.add_le_add hm hu
  obtain ⟨q,hq,⟨G⟩⟩ := hproj t ht (X.projected γ χ) (X.finite γ χ) (X.dimension γ χ) hm'
  have hq' : q ≤ J*t^2 :=
    (hq.trans hm').trans (Nat.mul_le_mul_right _ (by unfold J; omega))
  have hJ : J ≤ 10*J := by omega
  have h4 : 4 ≤ (2:ℝ)^(J*t^2) := by
    have h2 := hn.trans (Nat.le_mul_of_pos_left (t^2) (by unfold J; omega : 0 < J))
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h2)
  have hW' : 1 ≤ (2:ℝ)^(J*t^2)*W := by
    rw [show W = 1/(2:ℝ)^(A*t^2) from rfl,← mul_div_assoc,mul_one,one_le_div (by positivity)]
    exact scale_mono _ (by unfold J; omega)
  have hh' : h ≤ 2^(J*t^(r+1)) :=
    ((hh.trans hsize).trans (Nat.mul_le_mul_right _ (by unfold J; omega : A+A ≤ J))).trans
      Nat.lt_two_pow_self.le
  refine ⟨u,hu.trans (Nat.mul_le_mul_right _ (by unfold J; omega)),q,
    hq'.trans (Nat.mul_le_mul_right _ hJ),?_⟩
  exact Project.finish F X rfl G (by positivity) (by positivity) hW hhalf hf
    (fun v => (hf' v).trans (mul_le_mul_of_nonneg_right (scale_mono _ (by unfold J; omega))
      (norm_nonneg _)))
    h4 hscale (scale_mono _ (by unfold J; omega)) (scale_mono _ (by unfold J; omega))
    (by exact_mod_cast hq'.trans Nat.lt_two_pow_self.le) hW'
    (scale_mono _ (by unfold J; omega)) hh'

#print axioms project
end Cyclic.Orders.Flag
