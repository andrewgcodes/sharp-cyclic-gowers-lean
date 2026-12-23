import ShortSamplePartitions
import ShortSampleArray
import LinkDefs

/-! §14 sampling geometry. The final test represents the actual removed
readout at every input. The seed dimension is k*m even though the
analytic readout uses exponentially many samples. -/

noncomputable section
namespace Cyclic.Coord.Sampling
open Gowers.Glue
set_option autoImplicit false
variable {p k d m B : ℕ} [NeZero p] {L : ℝ}

theorem cost_le (hB : 2 ≤ B) (hk : k ≤ 3) (hm : m ≤ B) :
    cubeCost k m B ≤ B^12 := by
  have h4 : 4 ≤ B^2 := Nat.pow_le_pow_left hB 2
  have hq : k*m+1 ≤ B^3 := by
    have he := Nat.mul_le_mul hk hm
    rw [pow_succ B 2]
    exact (by omega : k*m+1 ≤ 4*B).trans (Nat.mul_le_mul_right _ h4)
  exact (Nat.mul_le_mul_left B (Nat.mul_le_mul h4 (Nat.pow_le_pow_left hq 3))).trans_eq (by ring)

theorem dimension_bound (hB : 2 ≤ B) (hk : k ≤ 3) (hm : m ≤ B) :
    2*(k*2*cubeCost k m B) ≤ B^30 := by
  have ht : 2*(k*2) ≤ B^18 :=
    (show 2*(k*2) ≤ 12 by omega).trans ((by decide : 12 ≤ 2^18).trans (Nat.pow_le_pow_left hB _))
  rw [← mul_assoc]
  exact (Nat.mul_le_mul ht (cost_le hB hk hm)).trans_eq (by ring)

theorem lip_le (hB : 2 ≤ B) (hk : k ≤ 3) (hm : m ≤ B) (hL : 0 ≤ L) (hL' : L ≤ 2^B) :
    Real.sqrt 2 * (2*(L*((2:ℝ)^B*cubeCost k m B))) ≤ (2:ℝ)^(B^30) := by
  have h₂ : Real.sqrt 2 ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  have hc : (cubeCost k m B : ℝ) ≤ 2^(B^12) := by
    exact_mod_cast (cost_le hB hk hm).trans Nat.lt_two_pow_self.le
  calc
    _ ≤ 2 * (2 * ((2:ℝ)^B * (2^B * 2^(B^12)))) := by gcongr
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_succ',← pow_succ']
      apply pow_le_pow_right₀ (by norm_num)
      have h₄ : 4 ≤ B^18 := (by decide : 4 ≤ 2^18).trans (Nat.pow_le_pow_left hB _)
      have he : B ≤ B^12 := Nat.le_self_pow (by decide) _
      rw [show B^30 = B^18 * B^12 by ring]
      exact (show B+(B+B^12)+1+1 ≤ 4*B^12 by omega).trans (Nat.mul_le_mul_right _ h₄)

theorem realizes (hB : 2 ≤ B) (hd : d+1 ≤ 3) (hm : m ≤ B) (hL : 0 ≤ L) (hL' : L ≤ 2^B) :
    Realizes (p := p) (d := d) (Fibre.Distance B) m L (TestReal (B^30)) := by
  intro ρ Y f u hρ hf h
  obtain ⟨D,hD,U,hU,v,hv,he⟩ := remove_orbit ρ Y hρ 0 u f hf h
  let b := remove 0 u f
  let C := 2*(L*((2:ℝ)^B*cubeCost (d+1) m B))
  have hc : 0 ≤ C := by unfold C; positivity
  have hb (x) : ‖(b x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact remove_unit 0 u f hf x
  have hl (x y) : ‖(b x : ℂ) - (b y : ℂ)‖ ≤ C * U.dist (v x) (v y) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact he x y
  obtain ⟨F,hF,heq⟩ := U.extend_decoder v (fun x => (b x : ℂ)) hc hb hl
  refine ⟨D,hD.trans (dimension_bound hB hd hm),U,?_,v,hv,F,⟨hF.1,?_⟩,heq⟩
  · intro i j l
    exact (hU i j l).trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide)
      (Nat.le_self_pow (by decide) _)))
  · exact fun x y => (hF.2 x y).trans
      (mul_le_mul_of_nonneg_right (lip_le hB hd hm hL hL') (U.dist_nonneg x y))

#print axioms partitions
#print axioms realizes
end Cyclic.Coord.Sampling
end
