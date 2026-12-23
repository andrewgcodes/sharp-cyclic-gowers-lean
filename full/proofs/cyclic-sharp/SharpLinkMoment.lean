import SharpLinkRadical
import SharpLinkSelection
import SharpDenomPrimitiveCut
import SharpPartnersRestriction
import SharpDescentFibrePrimitive
import SharpDescentFibreRadial

/-! Every prescribed rational subspace of the common radical admits
a further cut of bounded codimension with a large fourth moment. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory Coord
open Lifted.E2 (v β)
open scoped Classical Matrix
set_option autoImplicit false

variable {d N s r : ℕ} {G : Model d} {f : Regular.Readout G} {χ : Z (count G 3)}
  {U : Split (M G χ)} (p : Packet G f χ U N) (i : Primitive (count G 1) s)

def moment : ℝ :=
  ∫ z, ∫ ξ, ‖Ext.hat (Lifted.correctedK (M G χ) p.signal
    (v i) (β i (gaugeForm G χ U p.origin)) z) ξ‖^4 ∂Ext.μ (M G χ)ᵀ ∂haar s

theorem Good.comp {p : Packet G f χ U N} {i : Primitive (count G 1) s}
    (hi : p.Good i) (j : Primitive s r) : p.Good (i.comp j) :=
  ⟨(i.comp_K_le j).trans hi.passive,fun z hz => hi.middle z (i.comp_K_le j hz)⟩

theorem moment_cut :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d N : ℕ} {G : Model d} {f : Regular.Readout G}
      {χ : Z (count G 3)} {U : Split (M G χ)} (p : Packet G f χ U N),
      2 ≤ N → (∀ x, ‖f x‖ ≤ 1) → ∀ T : Submodule ℚ (VecQ (count G 1)),
      T ≤ (Mrat G χ).ker → (∀ z ∈ T, ∀ l ∈ p.span, ∀ y, form G l z y = 0) →
      ∃ (s : ℕ) (i : Primitive (count G 1) s), i.K ≤ T ∧ p.Good i ∧
        Nil.codim i.K ≤ Nil.codim T + C*N^2 ∧ eps (C*N) ≤ p.moment i := by
  obtain ⟨a,ha,hr⟩ := Lifted.restriction
  obtain ⟨b,hb,hb'⟩ := Lifted.radial_rank
  refine ⟨a*16+b*(a*16)^2+b*(a*16),by have := Nat.mul_le_mul_left 16 ha; nlinarith,?_⟩
  intro d N G f χ U p hn hf T ht hz
  obtain ⟨V,hV,hcut⟩ := Primitive.cutting T
  have hfib := p.fibre hf
  have hN : 2 ≤ 16*N := by omega
  have hN' : 2 ≤ a*(16*N) := hN.trans (Nat.le_mul_of_pos_left _ ha)
  obtain ⟨W,hVW,hW,_,hs⟩ := hr _ _ _ _ V hN (p.active.trans (by omega)) (p.data hf)
    hfib.sum hfib.bound phase_valid p.realize (p.high hf)
  let u := Split.choose (Split.freq W)
  let i := Primitive.ofSplit u
  have hK : i.K ≤ T := hcut W hVW u
  have hi : p.Good i := ⟨hK.trans ht,fun z h => hz z (hK h)⟩
  obtain ⟨L,hL,hkill⟩ := hb' (hi.radial hf) (hi.gauge hf) hfib hN' (hs u)
  let u' := Split.choose (Split.freq L)
  let j := Primitive.ofSplit u'
  have hk : Fibre.kills L j.torus := by
    intro k h z
    rw [show j.torus = u'.kernelTorus from Primitive.ofSplit_torus u']
    exact u'.kills h z
  have hij := hi.comp j
  have hscore : eps (b*(a*(16*N))) ≤ p.moment (i.comp j) :=
    (hkill j.torus j.torus_measurable hk).1.trans_eq
      (Lifted.E2.moment_comp i j hi.periodic_two (hij.radial hf) (hij.gauge hf) hfib)
  refine ⟨_,i.comp j,(i.comp_K_le j).trans hK,hij,?_,(Star.antitone_eps ?_).trans hscore⟩
  · rw [Primitive.nested_codim u u']
    have hx := Nat.mul_le_mul_left (a*16) (Nat.le_self_pow (by decide : 2 ≠ 0) N)
    nlinarith only [hV,hW,hL,hx, Nat.zero_le (b*(a*16)*N^2)]
  · rw [← mul_assoc a 16,← mul_assoc]
    apply Nat.mul_le_mul_right
    omega

#print axioms moment_cut
end Cyclic.Sharp.Vertical.Packet
end
