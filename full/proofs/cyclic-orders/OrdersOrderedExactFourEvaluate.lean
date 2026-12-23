import OrdersOrderedExactFourRound
import OrdersOrderedNearFourBand

/-! A single set of centered characters works on every compatible
lattice displacement, including displacements of arbitrarily large norm. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {p n t r d A C : ℕ}

namespace SlopeProof
variable [NeZero p]

theorem rounded_bits (hA : 1 ≤ A) (ht : 2 ≤ t)
    {χ : Fin r → ZMod p} (hr : r ≤ A*t^8) {B : Set (Slope χ)}
    (h : HalvingCover (sums (2^(t^9)) B) (sums (2^(A*t^9)) (slopeCell χ 2)) (A*t^17)) :
    ((2^(t^9) : ℕ) • rounded χ B).card ≤ 2^((A+(A+4)*A)*t^17) := by
  have hk : 2^(t^9) ≤ (2:ℕ)^(A*t^9) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hA)
  have hu : 2*(2^(t^9)+2^(A*t^9)*2)+3 ≤ (2:ℕ)^((A+4)*t^9) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show A*t^9+4 ≤ (A+4)*t^9 by
        rw [add_mul]; have := Nat.one_le_pow 9 t (by omega);omega))
    rw [pow_add]
    have h' : 1 ≤ (2:ℕ)^(A*t^9) := Nat.one_le_two_pow
    omega
  apply (rounded_count h).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu r)).trans
  rw [← pow_mul,← pow_add,add_mul A ((A+4)*A)]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add_left (show (A+4)*t^9*r ≤ (A+4)*A*t^17 from
    (Nat.mul_le_mul_left _ hr).trans_eq (by ring)) _

def centered (δ : Fin d → ZMod p) : ZMod p → Vec d :=
  GraphLift.band (fun _ => 1/2) (fun i => (δ i).val)

omit [NeZero p] in
theorem centered_bound (δ : Fin d → ZMod p) (x : ZMod p) (i : Fin d) :
    |centered δ x i| ≤ 1/2 := by
  have half : Int.fract (1/2:ℝ) = 1/2 := Int.fract_eq_self.mpr ⟨by norm_num,by norm_num⟩
  rw [centered,GraphLift.band,half,abs_le]
  exact ⟨by linarith [Int.fract_nonneg (U3.Denom.affine (fun _ => 1/2)
    (fun j => (δ j).val) x i)],by linarith [Int.fract_lt_one (U3.Denom.affine (fun _ => 1/2)
    (fun j => (δ j).val) x i)]⟩

theorem centered_char (δ : Fin d → ZMod p) (i : Fin d) (x : ZMod p) :
    ∃ m : ℤ, centered δ x i = ((δ i*x).val:ℝ)/p + m := by
  simpa only [centered,Int.cast_natCast,ZMod.natCast_zmod_val] using
    GraphLift.band_char (fun _ => 1/2) (fun i => (δ i).val) i x

theorem append {Y : ZMod p → Vec r} (hy : Lifts n Y) (δ : Fin d → ZMod p)
    (h : n+3*d ≤ C) : Lifts C (fun x => Fin.append (Y x) (centered δ x)) := by
  refine ⟨by have := hy.size;omega,?_,?_,?_⟩
  · intro x i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (hy.bound x i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    | right i =>
      rw [Fin.append_right]
      exact (centered_bound δ x i).trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans (one_le_pow₀ (by norm_num)))
  · intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hy.character i
    | right i => exact ⟨δ i,fun x => by rw [Fin.append_right];exact centered_char δ i x⟩
  · intro _
    have hr : Regular (3*d) (centered δ) := GraphLift.band_reg _ _
    apply GraphLift.ordered_regular.mpr
    refine (Ordered.Regular.combine (GraphLift.ordered_regular.mp hy.regular)
      (GraphLift.ordered_regular.mp hr) h Fin.append ?_)
    intro a b c e
    funext i
    cases i using Fin.addCases <;> simp

theorem dot_lift (χ : Fin r → ZMod p) {x : ZMod p} (y : Vec r)
    (hy : ∀ i, ∃ m : ℤ, y i = ((χ i*x).val:ℝ)/p + m)
    (z : Fin r → ℤ) :
    ∃ m : ℤ, (∑ i, (z i:ℝ)*y i) = ((freq χ z*x).val:ℝ)/p + m := by
  choose m hm using hy
  let v := ∑ i, z i * ((χ i*x).val:ℤ)
  have hv : (v:ZMod p) = freq χ z*x := by
    simp [v,freq,sum_mul,mul_assoc]
  obtain ⟨j,hj⟩ := GraphLift.cast_div v _ hv
  refine ⟨j+∑ i,z i * m i,?_⟩
  rw [Int.cast_add,← add_assoc,← hj]
  simp only [v,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_div,hm,mul_add,
    sum_add_distrib,mul_div_assoc]

theorem evaluate {Y : ZMod p → Vec r} {χ : Fin r → ZMod p}
    (hY : ∀ i x, ∃ m : ℤ, Y x i = ((χ i*x).val:ℝ)/p + m)
    (δ : Fin d → ZMod p) (v : Vec r) (z : Fin r → ℤ) (u : Fin d → ℤ)
    (he : freq χ z = freq δ u) (x : ZMod p) (β : Vec (r+d))
    (hb : Realizes (fun a => Fin.append (Y a) (centered δ a)) x β) :
    ∃ m : ℤ, (∑ i : Fin r, v i * β (i.castAdd d)) -
      (∑ i, (Fin.append (v-realVec r z) (realVec d u)) i * β i) = m := by
  have h₁ (i : Fin r) : ∃ m : ℤ, β (i.castAdd d) = ((χ i*x).val:ℝ)/p + m := by
    obtain ⟨l,hl⟩ := hY i x
    obtain ⟨k,hk⟩ := hb (i.castAdd d)
    simp only [Fin.append_left] at hk
    exact ⟨l-k,by rw [Int.cast_sub];linarith⟩
  have h₂ (i : Fin d) : ∃ m : ℤ, β (i.natAdd r) = ((δ i*x).val:ℝ)/p + m := by
    obtain ⟨l,hl⟩ := centered_char δ i x
    obtain ⟨k,hk⟩ := hb (i.natAdd r)
    simp only [Fin.append_right] at hk
    exact ⟨l-k,by rw [Int.cast_sub];linarith⟩
  obtain ⟨a,ha⟩ := dot_lift χ _ h₁ z
  obtain ⟨b,hb⟩ := dot_lift δ _ h₂ u
  rw [he] at ha
  refine ⟨a-b,?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Pi.sub_apply,sub_mul,sum_sub_distrib,Int.cast_sub]
  change (∑ i, v i * β (i.castAdd d)) -
    ((∑ i, v i * β (i.castAdd d)) - (∑ i, (z i:ℝ)*β (i.castAdd d)) +
       (∑ i, (u i:ℝ)*β (i.natAdd r))) = _
  linarith

end SlopeProof
end Cyclic.Orders.NearFour.Exact
end
