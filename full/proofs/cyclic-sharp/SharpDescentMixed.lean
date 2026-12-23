import SharpDescentMixedMean
import SharpGowersRank

/-!
# Mixed graph estimate for finite horizontal inputs and Haar tests

A bounded weight independent of the torus variable can be kept during
the graph estimate. Haar orthogonality then imposes exact integral cube
relations. The sharp zero-error case of Theorem 8.4 converts these into a
single low-rank set with polynomially large preimage.
-/
noncomputable section
namespace Cyclic.Sharp
open Finset
set_option autoImplicit false

theorem mixed_finite : MixedFinite := by
  obtain ⟨c,hc,h⟩ := Select.retained_rank
  refine ⟨c*128^2,by omega,?_⟩
  intro H _ _ n t hn E γ ψ F hψ hF hm hu
  obtain ⟨L,hL,hE,hr⟩ := h (n := 128*n) (by omega) E γ
    (Mixed.exact_cubes E γ ψ F hψ hF hm hu)
  refine ⟨L.image γ,hr.trans_eq (by ring),?_⟩
  have he : eps (c*128^2*n) ≤ eps (c*(128*n)) := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
  exact he.trans (hL.trans (Cube.pr_mono (fun a ha => ⟨hE a ha,mem_image_of_mem _ ha⟩)))

#print axioms mixed_finite

end Cyclic.Sharp
