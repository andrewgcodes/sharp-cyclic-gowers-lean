import OrdersNetworkFlagFull

/-! A single translate of the same smoothed function is already
a test. This does not use a sign condition on its Fourier multiplier. -/

noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
variable {p r d n L : ℕ} [NeZero p]
namespace BoxSmooth


lemma select_shift {w : Fin r → ZMod p → ℝ} (hw : Valid w) (g : X p r → ℂ) :
    ∃ c : X p r, (𝔼 h, ‖joint w g h‖^2) ≤
      ‖𝔼 h, g h * conj (joint w g (h+c))‖ := by
  let B := joint w g
  let A := fun c => 𝔼 h, g h * conj (B (h+c))
  have he : (↑(𝔼 h, ‖B h‖^2):ℂ) = 𝔼 y, (density w y:ℂ) * A (-y) := by
    have hi (h) : (↑(‖B h‖^2):ℂ) = 𝔼 y, (density w y:ℂ)*(g (h+y)*conj (B h)) := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
      conv_lhs => lhs; unfold B joint
      simp only [expect_mul,mul_assoc]
    rw [Complex.ofReal_expect]
    simp_rw [hi]
    rw [expect_comm]
    apply expect_congr rfl
    intro y _
    rw [← mul_expect]
    apply congrArg ((density w y:ℂ)*·)
    exact Fintype.expect_equiv (Equiv.addRight y) _ _ (fun h => by simp)
  obtain ⟨c,_,hc⟩ := exists_max_image univ (fun x => ‖A x‖) univ_nonempty
  refine ⟨c,?_⟩
  change (𝔼 h, ‖B h‖^2) ≤ ‖A c‖
  rw [← Real.norm_of_nonneg (expect_nonneg (s:=univ) (fun h _ => sq_nonneg ‖B h‖)),
    ← Complex.norm_real,he]
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  apply le_trans (b:=𝔼 y, density w y * ‖A c‖)
  · refine expect_le_expect fun y _ => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw.nn _)]
    exact mul_le_mul_of_nonneg_left (hc _ (mem_univ _)) (hw.nn _)
  rw [← expect_mul,hw.total,one_mul]

lemma avg_bdd {f : ZMod p → ℂ} (hf : Bdd f) : Bdd (avg (r:=r) f) := by
  intro h
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  apply expect_le univ_nonempty
  intro x _
  rw [der,corner,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => (norm_twist _ _).le.trans (hf _)

#print axioms select_shift
end BoxSmooth
end Cyclic.Orders.Flag
end
