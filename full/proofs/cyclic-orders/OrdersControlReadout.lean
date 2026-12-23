import OrdersControlSmooth
import ControlPeriodStep

/-!
# Reading on the right quotient

At clock s, evaluation at minus the integer part of s exactly absorbs
a change by a lattice jet on the right. Left steps stay uniformly
controlled even across the seam, by vanishing of the clock cutoff.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open Cyclic.Control.Period (Cut fract_unit weighted_diff)
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {F : Vec d → ℂ} {B L : ℝ} {ρ : ℝ → ℝ}

def readout (G : Model d) (F : Vec d → ℂ) (a : Coeff G) (ρ : ℝ → ℝ) (x : Jet G) :=
  let s := tick G x
  (ρ (Int.fract s) : ℂ) * F (G.mul (eval G a (Int.fract s)) (atTime G x (-↑⌊s⌋)))

lemma readout_le (hF : G.Decoder 1 L F) (a : Coeff G) (ρ : ℝ → ℝ) (x : Jet G) :
    ‖readout G F a ρ x‖ ≤ ‖ρ (Int.fract (tick G x))‖ := by
  simp only [readout,norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (hF.1 _)

lemma readout_invariant (hF : G.Decoder 1 L F) (a : Coeff G) (ρ : ℝ → ℝ) :
    (H G).Invariant (readout G F a ρ) := by
  intro x y hy
  obtain ⟨n,hn⟩ := tick_int G hy
  have he : -((⌊tick G x⌋:ℝ)+n) + n = -(⌊tick G x⌋:ℝ) := by ring
  simp only [readout,tick_mul,atTime_mul,hn,Int.fract_add_intCast,Int.floor_add_intCast,
    Int.cast_add,he]
  rw [← G.assoc,hF.invariant]
  simpa only [Int.cast_neg,Int.cast_add] using atTime_int G hy (-(⌊tick G x⌋+n))

lemma shift_cancel (a : Coeff G) (s : ℝ) (b : Jet G) (x : Vec d) :
    G.mul (shift G a s b) (G.mul (eval G a s) x) =
      G.mul (eval G a (s+tick G b)) (G.mul (atTime G b s) x) := by
  simp only [shift,G.assoc,G.inv_mul_cancel]

lemma readout_step {a : Coeff G} (hF : G.Decoder 1 L F) (hL : 0 ≤ L)
    (hρ : Cut B ρ) {C : ℝ} (hC : 1 ≤ C)
    (b x : Jet G) (ht : ‖tick G b‖ ≤ C*‖b‖)
    (hs : ‖shift G a (Int.fract (tick G x)) b‖ ≤ C*‖b‖) :
    ‖readout G F a ρ ((H G).mul b x) - readout G F a ρ x‖ ≤ (B*C+L*C)*‖b‖ := by
  let z := (H G).mul b x
  let s := Int.fract (tick G x)
  let t := Int.fract (tick G z)
  have hb : ‖tick G z-tick G x‖ ≤ C*‖b‖ := by
    rwa [show tick G z - tick G x = tick G b by rw [show z = _ from rfl,tick_mul,add_sub_cancel_right]]
  by_cases he : ⌊tick G x⌋ = ⌊tick G z⌋
  · have ht' : t = s + tick G b := by
      simp only [t,s,Int.fract,← he]
      rw [show tick G z = tick G b + tick G x from tick_mul _ _ _]
      ring
    have hts : ‖t-s‖ ≤ C*‖b‖ := by rwa [ht',add_sub_cancel_left]
    have h₁ := (hρ.lip (fract_unit (tick G z)) (fract_unit (tick G x))).trans
      (mul_le_mul_of_nonneg_left hts hρ.pos)
    let u := atTime G x (-↑⌊tick G x⌋)
    have h₂ := (hF.step hL (shift G a s b) (G.mul (eval G a s) u)).trans
      (mul_le_mul_of_nonneg_left hs hL)
    rw [shift_cancel,← ht'] at h₂
    have hz : atTime G z (-↑⌊tick G z⌋) = G.mul (atTime G b s) u := by
      rw [← he]
      unfold z
      rw [atTime_mul,show -(⌊tick G x⌋:ℝ)+tick G x = s by unfold s Int.fract;ring]
    change ‖(ρ t:ℂ)*F (G.mul (eval G a t) (atTime G z (-↑⌊tick G z⌋))) -
      (ρ s:ℂ)*F (G.mul (eval G a s) u)‖ ≤ _
    rw [hz,add_mul,mul_assoc,mul_assoc]
    exact (weighted_diff (hF.1 _) (hρ.size (fract_unit _))).trans (add_le_add h₁ h₂)
  have h₃ := (hρ.seam he).trans (mul_le_mul_of_nonneg_left hb hρ.pos)
  refine (norm_sub_le_of_le (readout_le hF a ρ z) (readout_le hF a ρ x)).trans ?_
  rw [add_comm,add_mul,mul_assoc]
  exact h₃.trans (le_add_of_nonneg_right (by positivity))

theorem readout_bound (G : Model d) (B L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {F : Vec d → ℂ}, G.Decoder 1 L F → ∀ {a : Coeff G},
      a ∈ Set.Icc 0 1 → ∀ {ρ}, Cut B ρ → (H G).Decoder 1 K (readout G F a ρ) := by
  obtain ⟨C,hC,h⟩ := shift_bound G
  refine ⟨max 2 (B*C+L*C),(by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _),?_⟩
  intro F hF a ha ρ hρ
  refine (H G).decoder_of_small_steps (r := 1)
    (le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_left _ _))
    (by rw [mul_one,one_add_one_eq_two];exact le_max_left _ _)
    (fun x => (readout_le hF a ρ x).trans (hρ.size (fract_unit _)))
    (readout_invariant hF a ρ) ?_
  intro b x hb
  obtain ⟨ht,hs⟩ := h a ha _ (fract_unit (tick G x)) b hb.le
  exact (readout_step hF hL hρ hC b x ht hs).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

lemma readout_flow {γ : ℝ → Vec d} (hγ : Regular G γ) (hi : ∀ z : ℤ, integral (γ z))
    (hF : G.Decoder 1 L F) (a : Coeff G) (ρ : ℝ → ℝ) {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) 1) :
    readout G F a ρ (flow G γ s) = (ρ s : ℂ) * F (G.mul (eval G a s) (γ s)) := by
  simp only [readout,tick_flow,Int.fract_eq_self.mpr hs,Int.floor_eq_zero_iff.mpr hs,
    Int.cast_zero,neg_zero,atTime_flow hγ,difference,zero_add,← G.assoc]
  rw [hF.invariant]
  exact G.inv_integral (by simpa using hi 0)

#print axioms readout_invariant
#print axioms readout_bound
#print axioms readout_flow
end Cyclic.Orders.Nil.Period
