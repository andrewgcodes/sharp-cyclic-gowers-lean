import OrdersSeedQuadratic

/-! From the full relative Fourier band obtain a single
guarded quadratic with its width and bit bounds intact.
The prime threshold is uniform over the later band. -/
noncomputable section
namespace Cyclic.Orders.Joint.Seed
open Finset Gowers
open NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p d r A B n m : ℕ}


lemma widen_cover {a b : ℕ} {D : Finset (ZMod p × ZMod p)} {U : Fin d → ZMod p}
    (h : Covered a (p*2^a) D U) (hle : a ≤ b) : Covered b (p*2^b) D U := by
  obtain ⟨T,hT,hc⟩ := h
  refine ⟨T,hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)),?_⟩
  intro z hz
  obtain ⟨t,ht,he,hb⟩ := hc z hz
  exact ⟨t,ht,he,hb.mono hle⟩

theorem band_chart (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {d : ℕ}, d ≤ A*n^2 →
    ∀ (f : ZMod p → ℂ) (U : Fin d → ZMod p) (P : Finset (ZMod p)),
      Bdd f → (∀ h ∈ P, InBox U (A*n) h) →
      eps (A*n) ≤ 𝔼 a, 𝔼 b, ∑ h ∈ P, ‖hat (delta a (delta b f)) h‖^2 →
      ∃ g, Quadratic (C*n^2) (C*n) g ∧ eps (C*n) ≤ corr f g := by
  obtain ⟨B,_,H⟩ := relative_graph A hA
  obtain ⟨C,hC,K⟩ := symmetric_graph (max A B) (hA.trans (le_max_left _ _))
  refine ⟨25004*C,by omega,?_⟩
  intro n hn
  obtain ⟨P,hP⟩ := K n hn
  refine ⟨max P (max 3 (2^(40*(C*n)))),?_⟩
  intro p _ hp d hd f U S hf hbox hmass
  obtain ⟨E,ξ,hE,hrow,hplus,hminus⟩ := H n hn hd f U S hf hbox hmass
  have ha : A*n ≤ max A B*n := Nat.mul_le_mul_right _ (le_max_left _ _)
  have hb : B*n ≤ max A B*n := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hu : ∀ x ∈ S, InBox U (max A B*n) x := by
    intro x hx
    obtain ⟨u,hu',he⟩ := hbox x hx
    exact ⟨u,fun i => (hu' i).trans (Nat.pow_le_pow_right (by decide) ha),he⟩
  obtain ⟨d',hd',r,hr',V,u,b,hv⟩ := hP (le_of_max_le_left hp)
    (hd.trans (Nat.mul_le_mul_right _ (le_max_left _ _))) f U S hf hu E ξ
    ((eps_le hb).trans hE) (fun x hx => (eps_le hb).trans (hrow x hx))
    ⟨widen_cover hplus hb,widen_cover hminus hb⟩
  obtain ⟨g,hg,he⟩ := quadratic_chart hC hn (le_of_max_le_right hp) hd' hr' hf hv
  refine ⟨g,hg.enlarge (Nat.mul_le_mul_right _ (by omega)) le_rfl,?_⟩
  exact (eps_le (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))).trans he

#print axioms widen_cover
#print axioms band_chart

end Cyclic.Orders.Joint.Seed
end
