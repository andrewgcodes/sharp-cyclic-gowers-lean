import OrdersCoefficientsNearFourGridDefs
import OrdersCoefficientsNearFourBand
import OrdersPromoteNearFourGridCentered

/-! Independent samples from a finite dual grid replace a Gaussian.
An arbitrary extension to the target is chosen once per grid point.
Taking differences gives positivity without putting a topology on the
discrete part of the output. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Module
open Sharp (eps)
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup G]
variable {d n L c : ℕ}

def mesh (L : ℕ) := eps (3*L+24)
def spread (L : ℕ) := 4*L+27

lemma grid_size (b : OrthonormalBasis (Fin d) ℝ E) (a : Grid n d) :
    ‖synth b a‖ ≤ (d:ℝ)*2^n := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, (2:ℝ)^n := by
      apply sum_le_sum
      intro i _
      rw [norm_smul,b.norm_eq_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (a i).isLt.le
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma mesh_pos (L : ℕ) : 0 < mesh L := eps_pos _

lemma mesh_bound (hd : d+2 ≤ 2^L) : 8*((d:ℝ)+1)/mesh L ≤ 2^spread L := by
  have h : (d:ℝ)+1 ≤ 2^L := by exact_mod_cast (by omega : d+1 ≤ 2^L)
  rw [mesh,eps,one_div,div_inv_eq_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℝ) ≤ 8)) (by positivity)).trans_eq
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_add,← pow_add,show 3+L+(3*L+24)=spread L by
    unfold spread; omega]

lemma short_sample (b : OrthonormalBasis (Fin d) ℝ E) {a : Grid n d}
    (hl : n ≤ L) (hd : d+2 ≤ 2^L) {x : E}
    (h : ‖x - mesh L • synth b a‖ ≤ mesh L/(8*((d:ℝ)+1))) :
    ‖x‖ ≤ 2 * mesh L * ((2:ℝ)^L)^2 := by
  have hp := mesh_pos L
  have h₁ : ‖x - mesh L • synth b a‖ ≤ mesh L :=
    h.trans (div_le_self hp.le (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  have h₂ : ‖synth b a‖ ≤ ((2:ℝ)^L)^2 := by
    rw [sq]
    exact (grid_size b a).trans (mul_le_mul (by exact_mod_cast (by omega : d ≤ 2^L))
      (pow_le_pow_right₀ (by norm_num) hl) (by positivity) (by positivity))
  have h₃ := norm_sub_norm_le x (mesh L • synth b a)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at h₃
  have h₄ : 1 ≤ ((2:ℝ)^L)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ hp.le,mul_le_mul_of_nonneg_left h₄ hp.le]

lemma pairing_small {x y z : E}
    (hx : ‖x‖ ≤ 2 * mesh L * ((2:ℝ)^L)^2)
    (hy : ‖y‖ ≤ 2 * mesh L * ((2:ℝ)^L)^2) (hz : ‖z‖ ≤ 16*(2:ℝ)^L) :
    |inner ℝ (x-y) z| ≤ 1/8000 := by
  have hb : ‖x-y‖ ≤ 4 * mesh L * ((2:ℝ)^L)^2 :=
    (norm_sub_le _ _).trans (by linarith only [hx,hy])
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul hb hz (norm_nonneg _) ((norm_nonneg _).trans hb)).trans
  rw [mesh,eps,pow_add,mul_comm 3 L,pow_mul]
  field_simp
  norm_num

variable [FiniteDimensional ℝ E]

def NetAt (c : ℕ) :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Λ : AddSubgroup V) (R : ℝ), 0 < R → (∀ z ∈ Λ, ‖z‖ ≤ R → z = 0) →
    ∀ x : V, ∃ y : V, (∀ z ∈ Λ, ∃ a : ℤ, inner ℝ y z = a) ∧
      ‖x-y‖ ≤ ((finrank ℝ V:ℝ)+2)^c/R

theorem samples (ht : NetAt c) (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (hn : n ≤ L) (hd : finrank ℝ E+2 ≤ 2^L) (π : E →+ G)
    (hf : Far π ((2:ℝ)^(L*c+spread L))) :
    ∃ (θ : Grid n (finrank ℝ E) → E) (χ : Grid n (finrank ℝ E) → G →+ UnitAddCircle),
      (∀ a, ‖θ a - mesh L • synth b a‖ ≤ mesh L / (8*((finrank ℝ E:ℝ)+1))) ∧
      (∀ a z, χ a (π z) = quotient (inner ℝ (θ a) z)) ∧
      ∀ a b z, ‖z‖ ≤ 16*(2:ℝ)^L → |inner ℝ (θ a-θ b) z| ≤ 1/8000 := by
  let R := (2:ℝ)^(L*c+spread L)
  choose θ hθ hclose using fun a : Grid n (finrank ℝ E) =>
    ht π.ker R (by unfold R; positivity) hf (mesh L • synth b a)
  have he (a : Grid n (finrank ℝ E)) :
      ‖θ a - mesh L • synth b a‖ ≤ mesh L / (8*((finrank ℝ E:ℝ)+1)) := by
    rw [norm_sub_rev]
    apply (hclose a).trans
    have h₁ : ((finrank ℝ E:ℝ)+2)^c ≤ (2:ℝ)^(L*c) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _
    have hp := mesh_pos L
    rw [div_le_div_iff₀ (by unfold R; positivity) (by positivity)]
    have h₂ := (div_le_iff₀ hp).mp (mesh_bound hd)
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    unfold R
    rw [pow_add]
    exact h₃.trans_eq (by ring)
  have hchar (a) : ∃ ψ : G →+ UnitAddCircle, ∀ z, ψ (π z) = quotient (inner ℝ (θ a) z) := by
    let f : E →+ UnitAddCircle := quotient.comp
      (AddMonoidHom.mk' (fun z => inner ℝ (θ a) z) (fun _ _ => inner_add_right _ _ _))
    apply extend_of_kernel π f
    intro z hz
    obtain ⟨m,hm⟩ := hθ a z hz
    change quotient (inner ℝ (θ a) z) = 0
    rw [hm,quot_int]
  choose χ hχ using hchar
  exact ⟨θ,χ,he,hχ,fun a a' _ hz => pairing_small (short_sample b hn hd (he a))
    (short_sample b hn hd (he a')) hz⟩

#print axioms samples
end Cyclic.Orders.NearFour.Metric
end
