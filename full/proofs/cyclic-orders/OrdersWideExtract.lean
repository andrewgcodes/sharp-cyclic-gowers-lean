import OrdersWideThreshold

/-! Read the original lattice coordinates against an
arbitrary real-valued linear map. All surviving combinations are
integer words of the original bit length. -/
noncomputable section
namespace Cyclic.Orders.Joint.Wide
open Finset
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {t b n A d d₀ : ℕ}

open Cyclic.Orders.NearFour.Extract
open Module Sharp
open U3.Short (Inside box box_finite)

def Extraction₄ (A C K N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ R, 1 ≤ R → R ≤ A*n^4 →
  ∀ {d p : ℕ} [NeZero p] (Z : Law (Grid p d)),
    (∀ m : ℕ, 1 ≤ m → m ≤ 2^n → (convPow Z m).H ≤ ↑(C*n*R)) →
    ∀ L : Sharp.Z d →ₗ[ℤ] ℝ, ∃ (k : ℕ) (U : Fin k → ℝ), k ≤ K*R ∧
      ∀ z : Sharp.Z d, Inside (p/(2:ℝ)^n) z →
        (∀ j : ℕ, j ≤ 2^n → (∑ x, |Z.mass (x+j•red p z) - Z.mass x|) ≤ 1/3) →
        IBox n U (L z)

theorem extract_four (h : DualWidths) (A C : ℕ) : ∃ K N : ℕ, Extraction₄ A C K N := by
  obtain ⟨D,_,hwidth⟩ := h
  obtain ⟨N,hN⟩ := threshold_four A C D
  refine ⟨price C D,N,?_⟩
  intro n hn R hR hr d p _ Z hH L
  have ready := hN n hn R hR hr
  let Ω := spectrum Z
  let ρ := (p:ℝ)/(2:ℝ)^n
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ (p:ℝ)/32 := by
    apply div_le_div_of_nonneg_left hp.le (by norm_num)
    exact (show (32:ℝ) = 2^5 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) ready.ln)
  let Λ := Submodule.span ℤ (box (valid Ω) ρ)
  have hv : Λ ≤ valid Ω := Submodule.span_le.mpr fun _ hx => hx.1
  have hbox : box Λ ρ = box (valid Ω) ρ := Set.ext fun _ =>
    ⟨fun hx => ⟨hv hx.1,hx.2⟩,fun hx => ⟨Submodule.subset_span hx,hx.2⟩⟩
  have hgen : Submodule.span ℤ (box Λ ρ) = Λ := by rw [hbox]
  have hcount := count Z ready.duration
    (moment_le (hH (time C n R) ready.duration ready.power)) hv
  have hdim := (rank_bound (NeZero.pos p) Λ hgen hcount ready.room ready.enough).le
  have hc : (box Λ ρ).ncard ≤ 2^(time C n R+3) := by
    refine (Set.ncard_le_ncard ?_ (box_finite Λ ((p:ℝ)/32))).trans hcount
    exact fun _ hx => ⟨hx.1,fun i => (hx.2 i).trans hρ'⟩
  obtain ⟨f,w,hf,hw,ht⟩ := hwidth Λ ρ hρ hgen
  have hprod := hw.trans ((Nat.mul_le_mul_left _ hc).trans (ready.bits hdim))
  obtain ⟨b,hb⟩ := readout f hf (L.comp ((coords Ω).comp Λ.subtype))
  obtain ⟨k,U,hk,hu⟩ := split (by have := ready.ln; omega : 2 ≤ n) w b hprod
  refine ⟨k,U,hk.trans (ready.split_cost hdim),fun z hz htv => ?_⟩
  have hs := lift_short Z z hz htv
  let y : Λ := ⟨lift Ω z,Submodule.subset_span ⟨valid_lift z,hs⟩⟩
  change IBox n U ((L.comp ((coords Ω).comp Λ.subtype)) y)
  rw [hb]
  exact hu _ (ht y hs)

#print axioms extract_four
end Cyclic.Orders.Joint.Wide
end
