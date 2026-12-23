import OrdersControlFlagStep
import OrdersControlFlagPath

/-! Exact agreement of horizontal translations inside the selected
chart. Each block has the same translation on duplicate coordinates
because integral discrepancies of magnitude below one vanish. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Nil Nil.Bin
open Sharp (eps)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Mask
open Agreement.Multi (flat)
variable {m r d : ℕ}

open Quant (Coeff read)
variable {p : ℕ} {K δ : ℝ}

lemma add_int {x y : Vec d} (hx : integral x) (hy : integral y) : integral (x+y) :=
  (flat d 0).mul_integral hx hy

lemma align {x y u s t : Vec d} (hx : integral (s+x)) (hy : integral (t+y))
    (hu : integral (u+x-y)) (hh : ‖u‖ ≤ δ) (hd : ‖t-s‖ ≤ δ) (he : δ < 1/2) :
    t+u = s := by
  have hint : integral (t+u-s) := by
    rw [show t+u-s = u+x-y - (s+x-(t+y)) by abel]
    exact Coord.integral.sub hu (Coord.integral.sub hx hy)
  apply sub_eq_zero.mp
  apply integral_small hint
  rw [show t+u-s = t-s+u by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

lemma center_delta [NeZero p] (U : Fin m → ZMod p) (x y : ZMod p) :
    integral (centered U y - centered U x - centered U (y-x)) := by
  intro i
  have h : ((center (U i*y) - center (U i*x) - center (U i*(y-x)) : ℝ) :
      UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_sub,center_circle,center_circle,center_circle,
      mul_sub,map_sub,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  rw [zsmul_eq_mul,mul_one] at hn
  exact ⟨_,hn.symm⟩

lemma torus_gap [NeZero p] (U : Fin m → ZMod p) (a x y : ZMod p) (hr : 1 ≤ r)
    (hk : StepControl r K) (hd₀ : 0 ≤ K*δ) (hs : K*δ < 1/2)
    (hd : ∀ i, (M r).dist (point (fun _ => path U a x.val i) 0)
      (point (fun _ => path U a y.val i) 0) ≤ δ) :
    ‖centered U ((y+a)-(x+a))‖ ≤ K*δ := by
  have ht (i : Fin m) : |center (U i*((y+a)-(x+a)))| ≤ K*δ := by
    obtain ⟨u,_,hu,_,hi,_⟩ := hk (fun _ _ => rfl) (fun _ _ => rfl) (hd i) (by linarith)
    let j : Fin r := ⟨0,hr⟩
    have hv := (Coord.abs_coord_le u j).trans hu
    obtain ⟨z,hz⟩ := hi j
    obtain ⟨v,hv'⟩ := path_int U a x i
    obtain ⟨w,hw⟩ := path_int U a y i
    obtain ⟨c,hc⟩ := center_delta U (x+a) (y+a) i
    let t := center (U i*((y+a)-(x+a)))
    have he : u j + t = ((z-v+w-c:ℤ) : ℝ) := by
      dsimp only [Pi.add_apply,Pi.sub_apply,centered] at hz hv' hw hc
      unfold t
      push_cast
      linarith
    have h₀ : |((z-v+w-c:ℤ):ℝ)| < 1 := by
      rw [← he]
      exact (abs_add_le _ _).trans_lt (by linarith [show |t| ≤ 1/2 from center_bound _])
    have hz₀ : z-v+w-c = 0 := by
      by_contra h'
      have h₁ : 1 ≤ |((z-v+w-c:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs h'
      linarith
    rw [hz₀,Int.cast_zero] at he
    exact (show |t| ≤ K*δ by rw [eq_neg_of_add_eq_zero_right he,abs_neg]; exact hv)
  exact (pi_norm_le_iff_of_nonneg hd₀).mpr fun i => by rw [Real.norm_eq_abs];exact ht i

lemma read_bound (hR : 1 ≤ K) (x : Vec d) (hx : ‖x‖ ≤ K) {G : Model d} (a : Coeff G)
    (ha : ∀ i, |a i| ≤ δ) (hd : 0 ≤ δ) :
    |read G a x| ≤ ((d:ℝ)+1)^G.step * (2*K)^G.step * δ := by
  have hc : (Fintype.card (Index G) : ℝ) ≤ ((d:ℝ)+1)^G.step := by exact_mod_cast index_card G
  unfold Quant.read
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (i) : |a i*mon i.val x| ≤ (2*K)^G.step*δ := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul (mon_estimate G hR hx hx i).1 (ha i) (abs_nonneg _) (by positivity)
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma read_gap (hR : 1 ≤ K) (x y : Vec d) (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K)
    {G : Model d} (a : Coeff G) (ha : ∀ i, |a i| ≤ 1) :
    |read G a x - read G a y| ≤
      ((d:ℝ)+1)^G.step * ((d:ℝ)*(2*K)^G.step * ‖x-y‖) := by
  have hc : (Fintype.card (Index G) : ℝ) ≤ ((d:ℝ)+1)^G.step := by exact_mod_cast index_card G
  simp only [Quant.read,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (i) : |a i*mon i.val x-a i*mon i.val y| ≤ d*(2*K)^G.step*‖x-y‖ := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans (mon_estimate G hR hx hy i).2
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

#print axioms torus_gap
end Mask
end Cyclic.Orders.Flag
end
