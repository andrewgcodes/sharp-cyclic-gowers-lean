import OrdersReclosePower

/-! A test on prepared data suffices for the full
fifth-order target. Its output concerns the function, so
the original graph can be replaced after recovering the
norm lower bound. The analytic test remains an explicit
hypothesis. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis S_axis)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false



open Cyclic.Orders.Flag (avg)

def PreparedTest (b : ℕ) : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃ C n : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → n ≤ t →
    ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ} {E : X p 3 → Prop} {ξ : X p 3 → ZMod p},
      unit f → Triple (Spectrum.cost 2*t^b) f E ξ →
      ∀ {T : Point (ZMod p) → Prop}, (∀ x, T x → E (toSteps p x)) → eps (L*t^b) ≤ pr T →
      Separate3 T (fun z => ((ξ (toSteps p z)).val:ℝ)/p) →
      ∀ {S : Sheet p}, S.Prepared T (fun z => ((ξ (toSteps p z)).val:ℝ)/p)
        (L*t^b) (L*t^(b+1)) (L*t^(2*b+2)) (L*t^(3*b)) →
      ∃ g : X p 4 → ℂ, Observes (C*t^(3*b)) (C*t^b) g ∧
        eps (C*t^b) ≤ ‖𝔼 h, avg (fun x => (f x:ℂ)) h * g h‖

set_option maxHeartbeats 1400000 in
theorem PreparedTest.triple {b : ℕ} (h : PreparedTest b) (hb : 3 ≤ b) : TripleTest := by
  obtain ⟨L,n₀,hL,h₀⟩ := fifth_prepared b hb 1 (by decide)
  obtain ⟨C,n₁,hC,h₁⟩ := h L hL
  let n₂ := max n₀ n₁
  let K := (n₂+2)^b+2^b
  have hk : 1 ≤ K := by unfold K;exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨C*K^3,Nat.mul_pos hC (Nat.one_le_pow _ _ hk),?_⟩
  intro n hn
  obtain ⟨t,ht,hnt,hlo,hhi⟩ := power_scale b n₂ hb n hn
  obtain ⟨M,hM⟩ := h₀ t ht (le_of_max_le_left hnt)
  obtain ⟨R,hR⟩ := h₁ t ht (le_of_max_le_right hnt)
  refine ⟨max M R,?_⟩
  intro p _ hp f E ξ hf he
  have hU := (eps_le hlo).trans (heavy_input he)
  simp only [one_mul] at hM
  obtain ⟨E',ξ',he',T,hT,hd,hs,S,hS⟩ := hM (le_of_max_le_left hp) hf hU
  obtain ⟨g,hg,hcorr⟩ := hR (le_of_max_le_right hp) hf he' hT hd hs hS
  have hD : C*t^(3*b) ≤ C*K^3*n^3 := by
    rw [mul_comm 3 b,pow_mul,mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi _)
  have hN : C*t^b ≤ C*K^3*n := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hhi.trans
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) K)))
  refine ⟨g,⟨hg.1,?_⟩,(eps_le hN).trans hcorr⟩
  intro y z
  apply Block.mono (g:=fun x => g (fun i => y i + (commonSlope 4*x+z))) (k:=4)
    (D:=C*t^(3*b)) (n:=C*t^b)
  · exact hg.2 y z
  · exact hD
  exact hN

theorem PreparedTest.combined {b : ℕ} (h : PreparedTest b) (hb : 3 ≤ b) :
    Goal.Combined 5 := combined_five_of_test (h.triple hb)

#print axioms PreparedTest.triple
#print axioms PreparedTest.combined

end Cyclic.Orders.Joint.Response
end
