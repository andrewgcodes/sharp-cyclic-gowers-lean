import SharpBalanceBranch
import SharpBalanceWeak
import SharpDescentBalanceCompact

/-! A low-norm approximation can be improved by the weak inverse
theorem. For a large-norm approximation the Haar theorem either
provides the final correlation or itself gives an improvement. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Finset Regular MeasureTheory
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

def Boost (δ ρ : ℝ) (T : Finset Entry) :=
  ∀ (p : ℕ) [NeZero p] (f s : ZMod p → ℂ), (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖s x‖ ≤ 1) →
    δ ≤ Gowers.U 4 f → Gowers.U 4 s < δ/2 → Improve T f s ρ

theorem boost (hw : Weak) {δ η : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (he : 0 < η) :
    ∃ (ρ : ℝ) (T : Finset Entry), 0 < ρ ∧ ρ ≤ η ∧ Boost δ ρ T := by
  obtain ⟨b,T,hb,hT⟩ := hw (δ/4) (by positivity) (by linarith)
  refine ⟨min b η,T,by positivity,min_le_right _ _,?_⟩
  intro p _ f s hf hs h hsmall
  let r := fun x => (2:ℂ)⁻¹ * (f-s) x
  have hr (x) : ‖r x‖ ≤ 1 := by
    simp only [r,norm_mul,norm_inv,Complex.norm_ofNat,Pi.sub_apply]
    linarith [norm_sub_le (f x) (s x),hf x,hs x]
  have hl : δ/4 ≤ Gowers.U 4 r := by
    have hh := Gowers.U_add_le 4 (f-s) s
    rw [show (fun x => (f-s) x + s x) = f by ext x; simp] at hh
    unfold r
    rw [Gowers.U_const_mul,norm_inv,Complex.norm_ofNat]
    linarith
  obtain ⟨B,hB,u,hc⟩ := hT p r hr hl
  have hmul : pairing r (B.term u) = (2:ℂ)⁻¹ * pairing (f-s) (B.term u) := by
    simp only [pairing,r,mul_assoc,mul_expect]
  rw [hmul,norm_mul,norm_inv,Complex.norm_ofNat] at hc
  exact ⟨B,hB,u,(min_le_left _ _).trans (by linarith)⟩

variable {δ η ρ : ℝ} {D : ℕ} {T : Finset Entry}

lemma large_case (A : Entry) (hA : Distributed A.model) (he : 0 < η)
    (hl : ρ ≤ η) (Ψ : Readout A.model)
    (hu : ∀ x, ‖Ψ x‖ ≤ 1) (hc : (observe A.model Ψ).Cover D)
    (hp : 4*η ≤ ‖pointPair A.model A.readout Ψ‖) : Generic A δ η ρ D := by
  let Φ : Readout A.model := ⟨fun y => A.readout y * conj (Ψ y),
    A.readout.continuous.mul (Complex.continuous_conj.comp Ψ.continuous)⟩
  let B : Entry := ⟨A.dim,A.model,Ψ,hu⟩
  obtain ⟨L,P,hL⟩ := hA Φ η he
  refine ⟨L,{observe A.model Ψ},{B},P,by simpa [Covered] using hc,?_⟩
  intro p _ hprime ht g hg f hf _
  have hpair : ‖pairing (A.term g) (B.term g) - pointPair A.model A.readout Ψ‖ ≤ η :=
    hL p hprime ht g hg
  by_cases hwin : η ≤ ‖pairing f (B.term g)‖
  · exact Or.inl ⟨by simpa [Covered] using hc,_,mem_singleton_self _,g.rep,g.polynomial,hwin⟩
  refine Or.inr ⟨B,mem_singleton_self _,g,?_⟩
  have eq : pairing (f-A.term g) (B.term g) = pairing f (B.term g) -
      pairing (A.term g) (B.term g) := by
    simp only [pairing,Pi.sub_apply,sub_mul,expect_sub_distrib]
  rw [eq,norm_sub_rev]
  rw [norm_sub_rev] at hpair
  linarith [norm_sub_norm_le (pointPair A.model A.readout Ψ) (pairing (A.term g) (B.term g)),
    norm_sub_norm_le (pairing (A.term g) (B.term g)) (pairing f (B.term g))]

theorem generic_step (A : Entry) (hA : Distributed A.model) (hC : Counts A.model)
    (hd : 0 < δ) (he : 0 < η) (hb : Boost δ ρ T) (hl : ρ ≤ η)
    (ha : (δ/4)^16 ≤ ‖fourth A.model A.readout‖ →
      ∃ Ψ : Readout A.model, (∀ x, ‖Ψ x‖ ≤ 1) ∧ (observe A.model Ψ).Cover D ∧
        4*η ≤ ‖pointPair A.model A.readout Ψ‖) : Generic A δ η ρ D := by
  by_cases h : (δ/4)^16 ≤ ‖fourth A.model A.readout‖
  · obtain ⟨Ψ,hu,hc,hp⟩ := ha h
    exact large_case A hA he hl Ψ hu hc hp
  obtain ⟨L,P,hL⟩ := hC A.readout ((δ/4)^16) (by positivity)
  refine ⟨L,∅,T,P,by simp [Covered],?_⟩
  intro p _ hprime ht g hg f hf hu
  refine Or.inr (hb p f _ hf (A.bound g) hu ?_)
  have hdif := (norm_sub_norm_le _ _).trans (hL p hprime ht g hg)
  rw [empirical_pow] at hdif
  by_contra! hlarge
  have hpow := pow_le_pow_left₀ (by positivity) hlarge 16
  have h2 : 2*(δ/4)^16 ≤ (δ/2)^16 := by
    rw [div_pow,div_pow]
    linarith only [show 0 ≤ δ^16 by positivity]
  change (δ/2)^16 ≤ Gowers.U 4 (pull A.model g.rep A.readout)^16 at hpow
  linarith

#print axioms boost
#print axioms generic_step
end Cyclic.Sharp.Balance
end
