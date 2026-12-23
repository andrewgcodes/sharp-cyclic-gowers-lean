import ControlPeriod

/-!
For the explicit period change the auxiliary Heisenberg blocks all
carry the same clock on the orbit. Taking the minimum of the cutoffs
extends the decoder off that orbit and protects every clock seam.
-/
noncomputable section
namespace Cyclic.U3.Period
open Coord Finset Control.Period
set_option autoImplicit false

structure Window (B : ℝ) (ρ : ℝ → ℝ) : Prop extends Cut B ρ where
  nonneg : ∀ {s}, s ∈ UnitI → 0 ≤ ρ s

variable {d : ℕ} {ρ : ℝ → ℝ} {B : ℝ}

lemma circle_window : Window 1 (fun s => Gowers.circleCut ↑s) :=
  ⟨circle_cut,fun {_} _ => Gowers.circleCut_nonneg _⟩

def gate (ρ : ℝ → ℝ) (x : Vec (d+1)) :=
  univ.inf' univ_nonempty (fun i => ρ (Int.fract (x i)))

lemma gate_min (ρ : ℝ → ℝ) (x : Vec (d+1)) :
    ∃ i, gate ρ x = ρ (Int.fract (x i)) := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => ρ (Int.fract (x i)))
  exact ⟨i,hi⟩

lemma gate_le (ρ : ℝ → ℝ) (x : Vec (d+1)) (i : Fin (d+1)) :
    gate ρ x ≤ ρ (Int.fract (x i)) :=
  inf'_le _ (mem_univ i)

lemma gate_const (x : Vec (d+1)) (ρ : ℝ → ℝ) {t : ℝ}
    (h : ∀ i, x i = t) (ht : t ∈ Set.Ico (0:ℝ) 1) : gate ρ x = ρ t := by
  obtain ⟨i,hi⟩ := gate_min ρ x
  rw [hi,h,Int.fract_eq_self.mpr ht]

lemma gate_int (x y : Vec (d+1)) (ρ : ℝ → ℝ) (hy : integral y) :
    gate ρ (x+y) = gate ρ x := by
  have he (i : Fin (d+1)) : Int.fract ((x+y) i) = Int.fract (x i) := by
    obtain ⟨n,hn⟩ := hy i
    rw [Pi.add_apply,hn,Int.fract_add_intCast]
  simp only [gate,he]

namespace Window
variable (h : Window B ρ)
include h

lemma gate_pos (x : Vec (d+1)) : 0 ≤ gate ρ x := by
  obtain ⟨i,hi⟩ := gate_min ρ x
  rw [hi]
  exact h.nonneg (fract_unit _)

lemma gate_size (x : Vec (d+1)) : ‖gate ρ x‖ ≤ 1 := by
  obtain ⟨i,hi⟩ := gate_min ρ x
  rw [hi]
  exact h.size (fract_unit _)

lemma gate_diff (x y : Vec (d+1)) (he : ∀ i, ⌊x i⌋ = ⌊y i⌋) :
    ‖gate ρ x - gate ρ y‖ ≤ B * ‖x-y‖ := by
  have aux (u v : Vec (d+1)) (huv : ∀ i, ⌊u i⌋ = ⌊v i⌋) :
      gate ρ u - gate ρ v ≤ B * ‖u-v‖ := by
    obtain ⟨i,hi⟩ := gate_min ρ v
    rw [hi]
    apply le_trans (sub_le_sub_right (gate_le ρ u i) _)
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply (h.lip (fract_unit _) (fract_unit _)).trans
    rw [Int.fract,Int.fract,huv,sub_sub_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u-v) i) h.pos
  rw [Real.norm_eq_abs,abs_le]
  have hv := aux y x (fun i => (he i).symm)
  rw [norm_sub_rev] at hv
  exact ⟨by linarith,aux x y he⟩

lemma gate_seam (x y : Vec (d+1)) {i} (he : ⌊x i⌋ ≠ ⌊y i⌋) :
    ‖gate ρ x‖ + ‖gate ρ y‖ ≤ B * ‖x-y‖ := by
  rw [Real.norm_of_nonneg (h.gate_pos x),Real.norm_of_nonneg (h.gate_pos y)]
  apply (add_le_add (gate_le _ x i) (gate_le _ y i)).trans
  have hv := h.seam he
  rw [Real.norm_of_nonneg (h.nonneg (fract_unit _)),
    Real.norm_of_nonneg (h.nonneg (fract_unit _)),norm_sub_rev] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) i) h.pos)

end Window

#print axioms Window.gate_diff
#print axioms Window.gate_seam
end Cyclic.U3.Period
