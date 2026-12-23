import OrdersPromoteMeasurable
import OrdersPromoteBudget

/-! All-order sharp promotion. The lower theorem is required only in
degree j-1. Reweighting precedes truncation, and only directions in
the designated rational common kernel are killed. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (eps)
open Promote
open scoped Classical
set_option autoImplicit false

theorem sharpPromote (k R : ℕ) : SharpPromote k R := by
  refine ⟨index k R * 2^k, Nat.succ_le_of_lt (by unfold index; positivity),?_⟩
  intro j n B d hj hk hn ih G hs hd f hf hmean
  obtain ⟨H,π,h⟩ := upgrade G hj B
  obtain ⟨F,hF,he⟩ := h.readout f hf
  have hc : ‖H.meanCube (k+1) F - G.meanCube (k+1) f‖ ≤ eps n / 2 :=
    (h.compare hj (mul_nonneg (by norm_num) (eps_pos _).le)
      (basic_of_lower R hj hk hs ih) (F := fun _ => f) (Q := fun _ => F) (fun _ => F.continuous)
      (fun _ => hf) (fun _ => he)).trans (width_le R hn hs hd)
  obtain ⟨e,J,hJ,ρ,hr,hker,g,hg,hu,hp⟩ :=
    H.truncate_average k (by rw [h.step,hs]; omega) F hF
  have ht : Continuous (π.follow ρ).toFun := hr.cont.comp h.cont
  refine ⟨e,J,hJ,π.follow ρ,ht,?_,?_,h.composite_kernel hk hj hker ht,?_,?_,g,hg,?_,?_⟩
  · intro x
    obtain ⟨y,_,rfl⟩ := hr.onto 1 x (J.level_one _)
    obtain ⟨z,rfl⟩ := h.bij.2 y
    exact ⟨z,rfl⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hr.lattice x hx
    obtain ⟨z,hz,rfl⟩ := h.lattice y hy
    exact ⟨z,hz,rfl⟩
  · rw [← face_eq G hj B,h.composite_layers hr ht]
  · intro i hi
    rw [← low_eq G hj B hi,h.composite_layers hr ht]
  · rw [← hu]
    apply (eps_half hn).trans
    rw [norm_sub_rev] at hc
    linarith only [hc,hmean,norm_sub_norm_le (G.meanCube (k+1) f) (H.meanCube (k+1) F)]
  intro A
  rw [hp,Model.Hom.follow_induced]
  exact h.pairing he _ (A.continuous.comp (ρ.continuous_induced hr.cont))

#print SharpPromote
#print FaceLower
#print PromoteAt
#print axioms sharpPromote
end Cyclic.Orders.Nil
end
