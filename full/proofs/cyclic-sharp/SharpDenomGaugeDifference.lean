import SharpDenomGaugeShift

/-! Exact change of the automorphy phase in a central-by-one
direction, including periods with both active and passive parts. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))
variable (U : Split (M G χ))
open scoped Matrix


variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)}
  {l₀ l : MidFreq G} {w z : Horiz G}

theorem active_difference (hT : Radical G χ W T) (hz : z ∈ T)
    (hl : coset G W l₀ l) (n : Period G) (a : Horiz G) :
    let h := actPart G χ U (realZ n)
    let l' := l + M G χ *ᵥ n
    increment G χ U h l l' (a+z) - increment G χ U h l l' a =
      pairing l₀ (B G h z) + R G χ h z := by
  intro h l'
  have he (x) : pairing l' x = pairing l x + pairing χ (D G h x) := by
    have h₁ := splitParts G χ U (realZ n)
    have h₂ := D_add_left G h (passPart G χ U (realZ n)) x
    rw [show h+passPart G χ U (realZ n) = realZ n from h₁] at h₂
    unfold l'
    rw [pairing_add,M_pair,h₂,map_add,(mem_kernel G χ _).mp
      (pass_mem G χ U (realZ n)),add_zero]
  have h₁ := active_increment G χ U (h := h) (act_act G χ U _) (a+z) he
  have h₂ := active_increment G χ U (h := h) (act_act G χ U _) a he
  rw [map_add,act_of_mem G χ U (hT.passive hz),add_zero,map_add,
    pass_of_mem G χ U (hT.passive hz),R_add_right G χ h (pass_mem G χ U a) (hT.passive hz)]
    at h₁
  have hb : B G h (passPart G χ U a + z) = B G h (passPart G χ U a)+B G h z := by
    rw [← Blinear_apply,map_add,Blinear_apply,Blinear_apply]
  rw [hb,map_add,show pairing l' (B G h z) = pairing l₀ (B G h z) from
    Radical.shift_eq G χ hT hz hl h n] at h₁
  linarith only [h₁,h₂]

theorem passive_difference (hT : Radical G χ W T) (hz : z ∈ T)
    (hl : coset G W l₀ l) (n : Period G) (a : Horiz G) (hw : w ∈ kernel G χ) :
    let l' := l + M G χ *ᵥ n
    increment G χ U w l' l' (a+z) - increment G χ U w l' l' a =
      -(pairing l₀ (B G z w) + A G χ z w)/2 := by
  intro l'
  have hb : pairing l' (B G z w) = pairing l₀ (B G z w) := by
    unfold l'
    rw [C_skew G z w,map_neg,map_neg,Radical.shift_eq G χ hT hz hl]
  rw [passive_increment G χ U _ _ hw,passive_increment G χ U _ _ hw]
  simp only [passivePhase,map_add,pass_of_mem G χ U (hT.passive hz),B_add_left,
    A_add G χ _ (hT.passive hz) hw,hb]
  ring

theorem gaugePhase_difference (hT : Radical G χ W T) (hz : z ∈ T)
    {x : Cover G} (hl : coset G W l₀ x.2) (n : Period G) :
    gaugePhase G χ U n (x+(z,0)) - gaugePhase G χ U n x = gaugeB G χ U l₀ (realZ n) z := by
  obtain ⟨a,l⟩ := x
  change coset G W l₀ l at hl
  let h := actPart G χ U (realZ n)
  let w := passPart G χ U (realZ n)
  have hw : w ∈ kernel G χ := pass_mem G χ U _
  have he := active_difference G χ U hT hz hl n a
  have hp := passive_difference G χ U hT hz hl n (a+h) hw
  have hi (x) : gaugePhase G χ U n (x,l) =
      increment G χ U h l (l + M G χ *ᵥ n) x +
      increment G χ U w (l + M G χ *ᵥ n) (l + M G χ *ᵥ n) (x+h) +
      (pairing (l + M G χ *ᵥ n) (C G h w) + H G χ h w) := by
    rw [gaugePhase_eq,← increment_comp G χ U h hw,
      show h+w=realZ n from splitParts G χ U _]
  rw [Prod.mk_add_mk,add_zero,hi,hi,add_right_comm a z h]
  change _ = pairing l₀ (B G h z) + R G χ h z - (pairing l₀ (B G z w) + A G χ z w)/2
  dsimp only at he hp
  unfold h at *
  linarith only [he,hp]

theorem gaugePhase_bilinear (hT : Radical G χ W T) (hz : z ∈ T)
    {x : Cover G} (hl : coset G W l₀ x.2) (n : Period G) :
    gaugePhase G χ U n (x+(z,0)) =
      gaugePhase G χ U n x + gaugeForm G χ U l₀ (realZ n) z := by
  rw [add_comm (gaugePhase G χ U n x),← gaugeB_bilinear G χ U hT hz]
  exact sub_eq_iff_eq_add.mp (gaugePhase_difference G χ U hT hz hl n)

#print axioms active_difference
#print axioms passive_difference
#print axioms gaugePhase_difference
#print axioms gaugePhase_bilinear
end Cyclic.Sharp.Vertical
end
