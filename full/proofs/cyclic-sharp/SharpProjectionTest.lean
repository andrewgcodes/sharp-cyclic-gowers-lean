import SharpLinkTest

/-! Retain the actual quotient kernel and an invariant test before
replacing that test by a Lipschitz function on the target. -/
noncomputable section
namespace Cyclic.Sharp
open Coord Vertical MeasureTheory Transfer
open scoped Classical ComplexConjugate
set_option autoImplicit false

namespace Projection

def Witness {d : ℕ} (G : Model d) (f : Regular.Readout G) (D n : ℕ) : Prop :=
  ∃ P, KernelModel G P D ∧ ∃ J : G.Space → ℂ, Measurable J ∧ (∀ x, ‖J x‖ ≤ 1) ∧
    constantAlong G P J ∧ eps n ≤ ‖∫ x, f x * conj (J x) ∂G.haar‖

theorem Witness.mono {d D n D' n' : ℕ} {G : Model d} {f : Regular.Readout G}
    (h : Witness G f D n) (hd : D ≤ D') (hn : n ≤ n') : Witness G f D' n' := by
  obtain ⟨P,⟨e,he,ht⟩,J,hJ,hu,hi,hc⟩ := h
  exact ⟨P,⟨e,he.trans hd,ht⟩,J,hJ,hu,hi,(Star.antitone_eps hn).trans hc⟩

open Vertical.Packet
variable {d N n s : ℕ} {G : Model d} {f : Regular.Readout G} {χ : Z (count G 3)}
  {U : Cyclic.Sharp.Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}

lemma last (h : p.Flat i) (hf : ∀ x, ‖f x‖ ≤ 1) (hn : 2 ≤ n)
    (he : eps n ≤ p.moment i) :
    Witness G f (8*(N+1)^2 + 3*(Nil.codim i.K + finalCost*n)) (finalCost*n+3) := by
  obtain ⟨r,j,t,hj,ht⟩ := h.wave hf hn he
  have hF := p.track_field (i.comp j) hf
  have hG := p.offset_field i j t hf
  have hn' : 2 ≤ 4567104*n := by omega
  obtain ⟨W,hr,hw⟩ := hF.weights.extract hn' (ht.trans (Last.wave_le hF hG _ (h.offset_power j t)))
  let u := Cyclic.Sharp.Split.choose (Cyclic.Sharp.Split.freq W)
  let k := Primitive.ofSplit u
  have hk : ∀ l ∈ W, ∀ z, UnitAddTorus.mFourier l (k.torus z) = 1 := by
    intro l hl z
    rw [show k.torus = u.kernelTorus from Primitive.ofSplit_torus u]
    exact u.kills hl z
  have ha := h.descend j
  have hb := ha.descend k
  have hdim : Nil.codim ((i.comp j).comp k).K ≤ Nil.codim i.K + finalCost*n := by
    rw [Primitive.comp_codim,Primitive.comp_codim,Primitive.split_codim u,finalCost]
    omega
  have hψ := p.kernel_model hb.passive hdim hb.middle hb.top
  have hl : eps (finalCost*n) ≤ p.projectedEnergy ((i.comp j).comp k) :=
    (Star.antitone_eps (by unfold finalCost;omega)).trans
      (hw.trans (ha.projected_lower hf W k hk))
  obtain ⟨J,hJ,hu,hi,hc⟩ := hb.projected_test hf (by unfold eps;positivity) hl
  have h₁ : eps (finalCost*n+3) = eps (finalCost*n)/8 := by
    rw [eps,eps,pow_add,div_div];norm_num
  exact ⟨_,hψ,J,hJ,hu,hi,h₁.le.trans hc⟩

theorem continuous :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d n : ℕ}, 2 ≤ n → ∀ (G : Model d) (f : Regular.Readout G),
      (∀ x, ‖f x‖ ≤ 1) → eps n ≤ ‖Regular.fourth G f‖ → Witness G f (C*n^2) (C*n) := by
  obtain ⟨a,ha,hp⟩ := select_packet
  obtain ⟨b,hb,H⟩ := flat_moment
  let C := 32 + 3*(b+finalCost*b)
  refine ⟨C*a^2,by unfold C; exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro d n hn G f hf he
  obtain ⟨χ,U,⟨p⟩⟩ := hp hn G f hf he
  have hN : 2 ≤ a*n := hn.trans (Nat.le_mul_of_pos_left n ha)
  obtain ⟨s,i,hi,hc,hm⟩ := H p hN hf
  have ht := last hi hf (hN.trans (Nat.le_mul_of_pos_left _ hb)) hm
  apply ht.mono
  · rw [mul_assoc C,← mul_pow]
    have hsq := Nat.pow_le_pow_left (show a*n+1 ≤ 2*(a*n) by omega) 2
    have ha' := Nat.mul_le_mul_left (finalCost*b) (Nat.le_self_pow (by decide : 2 ≠ 0) (a*n))
    unfold C
    nlinarith only [hsq,hc,ha']
  · apply le_trans _ (Nat.mul_le_mul_right n
      (Nat.mul_le_mul_left C (Nat.le_self_pow (by decide : 2 ≠ 0) a)))
    rw [mul_assoc C]
    unfold C
    nlinarith only [hN,Nat.zero_le (b*(a*n)),Nat.zero_le (finalCost*(b*(a*n)))]

#print axioms continuous
end Projection
end Cyclic.Sharp
end
