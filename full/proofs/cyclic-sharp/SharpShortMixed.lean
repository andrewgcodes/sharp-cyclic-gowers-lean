import SharpShortMixedTest
import SharpDescentMixed

/-! The mixed square test selects a popular low-rank set of integral
frequencies. The translation is common to the entire test. Orthogonality
in z is exact, and the label alphabet affects only the mesh threshold. -/

noncomputable section
namespace Cyclic.Sharp
open Finset MeasureTheory
open scoped Classical BigOperators
set_option autoImplicit false

namespace Mesh

lemma selected_bound {C n : ℕ} (hn : 2 ≤ n) :
    C*(n+1)^2 ≤ (4*C+1)*n^2 ∧ eps ((4*C+1)*n) ≤ eps (C*(n+1)) / 2 := by
  constructor
  · refine (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : n+1 ≤ 2*n) 2)).trans ?_
    rw [mul_pow,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [eps,eps,div_div,← pow_succ]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

end Mesh
open Mesh

theorem mixed_torus (h : MixedFinite) : MixedTorus := by
  obtain ⟨C,_,hC⟩ := h
  refine ⟨4*C+1,by omega,?_⟩
  intro d n t hn E γ ψ F hE hγ hfin hψ hF hb hf hh
  have hm := test_measurable hE hγ hψ hF
  have hu := test_bound E γ hb hf
  have ht : eps n ≤ ∫ z, ‖∫ u, test E γ ψ F z u ∂cubeMeasure 2 d‖ ∂haar t := by
    simp_rw [test_integral hm hu]
    exact hh
  let σ := eps (C*(n+1))
  have hσ : 0 < σ := by unfold σ eps; positivity
  have hη : 0 < eps n * σ / 8 := by unfold eps; positivity
  obtain ⟨N,hN⟩ := label_control E γ hE hγ hfin hη
  obtain ⟨D,hi,hD,hd,hbound⟩ := hN (N+1) (Nat.le_succ _)
  obtain ⟨u,hs,he⟩ := choose_translate hm hu ht (N+1) hi hD hσ hd
  unfold score at hs
  simp_rw [test_grid] at hs
  let v := shifted (N+1) u
  have hh' (w : Gowers.Slots 2) (x : Grid (N+1) d) :
      Measurable (fun z => translateSlots (N+1) u F z w x) :=
    (hF w).comp (measurable_id.prodMk measurable_const)
  obtain ⟨W,hr,hw⟩ := hC (H := Grid (N+1) d) (n := n+1) (by omega)
    (E ∘ v) (γ ∘ v) (ψ ∘ v) (translateSlots (N+1) u F)
    (fun a => hb _) (fun z w x => hf _ _ _) hh' hs
  have hmass : σ ≤ (steps 2 d).real {a | E a ∧ γ a ∈ W} + D u :=
    hw.trans (hbound u W)
  obtain ⟨h₁,h₂⟩ := selected_bound (C := C) hn
  refine ⟨W,hr.trans h₁,h₂.trans ?_⟩
  change σ / 2 ≤ _
  linarith only [hmass,he]

theorem mixed_torus_unconditional : MixedTorus := mixed_torus mixed_finite

#print axioms mixed_torus
#print axioms mixed_torus_unconditional
end Cyclic.Sharp
end
