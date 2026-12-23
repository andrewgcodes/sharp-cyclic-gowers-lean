import SharpDenomGaugeLinear

/-! Phase increments on the real cover. A real step can be split
before taking its character class. Thus all differences below are
equalities in ℝ, not only modulo the integers. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))
variable (U : Split (M G χ))
open scoped Matrix


def increment (h : Horiz G) (l l' : MidFreq G) (a : Horiz G) : ℝ :=
  -pairing l' (C G a h) - H G χ a h + Γ G χ U (a+h,l') - Γ G χ U (a,l)

theorem gaugePhase_eq (n : Period G) (a : Horiz G) (l : MidFreq G) :
    gaugePhase G χ U n (a,l) =
      increment G χ U (realZ n) l (l + M G χ *ᵥ n) a := by
  simp only [gaugePhase,shiftVector,modePhase,increment,Prod.mk_add_mk,w₂,w₃,map_neg,
    H,sub_eq_add_neg]

theorem Γ_passive (a : Horiz G) (l : MidFreq G) {w : Horiz G} (hw : w ∈ kernel G χ) :
    Γ G χ U (a+w,l) = pairing l (C G (actPart G χ U a) (passPart G χ U a+w)) +
      H G χ (actPart G χ U a) (passPart G χ U a+w) + q G χ (passPart G χ U a+w) +
      pairing l (C G (passPart G χ U a+w) (passPart G χ U a+w))/2 := by
  simp only [Γ,straightPhase,map_add,pass_of_mem G χ U hw,act_of_mem G χ U hw,add_zero]

theorem passive_increment (a : Horiz G) (l : MidFreq G) {w : Horiz G}
    (hw : w ∈ kernel G χ) :
    increment G χ U w l l a = passivePhase G χ U l w (a,l) := by
  have hh := H_shift G χ (actPart G χ U a) (passPart G χ U a) hw
  rw [splitParts] at hh
  have hq := H_decompose G χ (pass_mem G χ U a) hw
  have hc := C_add_left G (actPart G χ U a) (passPart G χ U a) w
  rw [splitParts] at hc
  rw [increment,Γ_passive G χ U a l hw,hc]
  simp only [Γ,straightPhase,passivePhase,B,C_add_left,C_add_right,map_add,map_sub]
  linarith only [hh,hq]

theorem gaugePhase_passive (n : Period G) (hn : realZ n ∈ kernel G χ) (x : Cover G) :
    gaugePhase G χ U n x = passivePhase G χ U x.2 (realZ n) x := by
  obtain ⟨a,l⟩ := x
  rw [gaugePhase_eq,(kernel_integer G χ n).mp hn,add_zero,passive_increment G χ U _ _ hn]

variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)}
  {l₀ l l' : MidFreq G} {h w z : Horiz G}

theorem gaugePhase_radical (hT : Radical G χ W T) {n : Period G} (hn : realZ n ∈ T)
    {x : Cover G} (hx : coset G W l₀ x.2) :
    gaugePhase G χ U n x = passivePhase G χ U l₀ (realZ n) x := by
  rw [gaugePhase_passive G χ U n (hT.passive hn)]
  simp only [passivePhase,Radical.label_eq G χ hT hn hx]

theorem increment_comp (h : Horiz G) (hw : w ∈ kernel G χ)
    (l l' : MidFreq G) (a : Horiz G) :
    increment G χ U (h+w) l l' a =
      increment G χ U h l l' a + increment G χ U w l' l' (a+h) +
      (pairing l' (C G h w) + H G χ h w) := by
  have hh := H_cocycle G χ a h hw
  simp only [increment,C_add_right,C_add_left,map_add,add_assoc a h w]
  linarith only [hh]

theorem active_increment (ha : actPart G χ U h = h) (a : Horiz G)
    (hl : ∀ x, pairing l' x = pairing l x + pairing χ (D G h x)) :
    increment G χ U h l l' a - increment G χ U h l l' (actPart G χ U a) =
      pairing l' (B G h (passPart G χ U a)) + R G χ h (passPart G χ U a) := by
  have hz : passPart G χ U h = 0 := by rw [← ha,pass_act]
  have hh := active_cocycle G χ (actPart G χ U a) h (pass_mem G χ U a)
  rw [splitParts] at hh
  have hc := C_add_left G (actPart G χ U a) (passPart G χ U a) h
  rw [splitParts] at hc
  have hg (x : Horiz G) (l : MidFreq G) (hx : actPart G χ U x = x)
      (hp : passPart G χ U x = 0) : Γ G χ U (x,l) = 0 := by
    simp only [Γ,straightPhase,hp,hx,H_zero,q_zero,← Clinear_apply,map_zero,zero_div,add_zero]
  have h₁ := hg (actPart G χ U a) l (act_act _ _ _ _) (pass_act _ _ _ _)
  have h₂ := hg (actPart G χ U a+h) l' (by rw [map_add,act_act,ha])
    (by rw [map_add,pass_act,hz,add_zero])
  have hv := hl (C G (actPart G χ U a) (passPart G χ U a))
  have ht := hl (C G (passPart G χ U a) (passPart G χ U a))
  rw [increment,increment,h₁,h₂,hc]
  simp only [Γ,straightPhase,map_add,ha,hz,add_zero,C_add_left,B,map_sub,R]
  linarith only [hh,hv,ht]

#print axioms gaugePhase_radical
#print axioms increment_comp
#print axioms active_increment

end Cyclic.Sharp.Vertical
end
