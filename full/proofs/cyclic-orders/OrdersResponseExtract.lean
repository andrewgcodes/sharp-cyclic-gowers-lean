import OrdersDropNearFourExtract

/-! Allow the number of active directions to grow as the fourth
power of the precision. Only the threshold in the numerical
inequalities changes, independently of the group or its periods. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open NearFour NearFour.Extract Denom.Exact Sharp Module Filter
open U3.Short (Inside box box_finite)
lemma fourth_threshold (A C D : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ R, 1 ≤ R → R ≤ A*n^4 → Ready C D n R := by
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 5, eventually_small (2*(C+1)*A) 5,
    eventually_small ((32*rankCost C*A)^2) 8, eventually_small (D*(rankCost C*A+1)) 4]
    with n hn h1 h2 h3
  intro R hR hr
  refine ⟨hn,hR,?_,?_,?_⟩
  · refine (Nat.mul_le_mul_left (2*(C+1)*n) hr).trans ?_
    exact le_trans (le_of_eq (by ring)) h1
  · have h : (32*(rankCost C*R))^2 ≤ 2^n := by
      refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left _ hr)) 2).trans ?_
      exact le_trans (le_of_eq (by ring)) h2
    have h' : (2^(n/2))^2 ≤ (2:ℕ)^n := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      (by rw [mul_pow,sq (2^n)]; exact Nat.mul_le_mul h h')
  · refine le_trans ?_ h3
    rw [mul_assoc D,add_mul,one_mul,mul_assoc (rankCost C)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hr)
      (Nat.one_le_pow _ _ (by omega)))

def WideExtraction (A C K N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ R, 1 ≤ R → R ≤ A*n^4 →
  ∀ {d p : ℕ} [NeZero p] (Z : Law (Grid p d)),
    (∀ m : ℕ, 1 ≤ m → m ≤ 2^n → (convPow Z m).H ≤ ↑(C*n*R)) →
    ∀ L : Sharp.Z d →ₗ[ℤ] ℝ, ∃ (k : ℕ) (U : Fin k → ℝ), k ≤ K*R ∧
      ∀ z : Sharp.Z d, Inside (p/(2:ℝ)^n) z →
        (∀ j : ℕ, j ≤ 2^n → (∑ x, |Z.mass (x+j•red p z) - Z.mass x|) ≤ 1/3) →
        IBox n U (L z)

theorem wide_extract (h : DualWidths) (A C : ℕ) : ∃ K N : ℕ, WideExtraction A C K N := by
  obtain ⟨D,_,hwidth⟩ := h
  obtain ⟨N,hN⟩ := fourth_threshold A C D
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

#print axioms wide_extract
end Cyclic.Orders.Joint.Response
end
