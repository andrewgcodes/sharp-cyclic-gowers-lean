import OrdersNetworkNearFourTV

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
namespace Mask
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}

private lemma avg_bool (f : Bool → ℝ) : (Law.unif Bool).avg f = (f true+f false)/2 := by
  simp [Law.avg,Law.unif];ring

lemma translation (Z : Law G) (v : G) (h :
    Z.cost ((Law.unif Bool).map (fun b => if b then v else 0)) ≤ 1/1000) :
    (∑ x, |Z.mass (x+v)-Z.mass x|) ≤ 1/3 := by
  let μ := Law.unif Bool
  let w : Bool → G := fun b => if b then v else 0
  let K := fun b => Z.map (fun x => x + w b)
  let r := μ.bind K
  have hr : Z.conv (μ.map w) = r := by
    apply Law.avg_ext
    intro f
    simp only [Law.avg_conv,Law.avg_map,r,Law.avg_bind,K]
    exact Law.avg_swap _ _ (fun x b => f (x+w b))
  have he : μ.IC K = Z.cost (μ.map w) := by
    have hk (b) : (K b).H = Z.H := Law.H_map_inj Z _ (add_left_injective _)
    rw [Law.IC,Law.cost,hr]
    simp only [hk,Law.avg_const,r]
  rw [show (fun b : Bool => if b then v else (0:G)) = w from rfl,← he,Law.IC_KL,avg_bool] at h
  have hs (b) : sublaw (K b) r :=
    fun x hx => (μ.bind_support K _).mpr ⟨b,Law.unif_positive b,hx⟩
  let a := fun b => ∑ x, |(K b).mass x - r.mass x|
  have hp (b) : a b ^ 2 ≤ 4 * (K b).KL r := pinsker (hs b)
  have hd : a false + a true ≤ 1/3 := by
    change ((K true).KL r + (K false).KL r)/2 ≤ 1/1000 at h
    nlinarith only [hp true,hp false,h,sq_nonneg (a false - a true)]
  have ht (x : G) : (K true).mass (x+v) = Z.mass x := by
    simp [K,w,Law.mass_map]
  have hf : K false = Z := by simp [K,w]
  apply le_trans _ hd
  unfold a
  rw [← sum_add_distrib,← Equiv.sum_comp (Equiv.addRight v)
    (fun y => |(K false).mass y - r.mass y| + |(K true).mass y - r.mass y|)]
  apply sum_le_sum
  intro x _
  change _ ≤ |(K false).mass (x+v) - r.mass (x+v)| + |(K true).mass (x+v) - r.mass (x+v)|
  rw [ht,hf,abs_sub_comm (Z.mass x) (r.mass _)]
  exact abs_sub_le _ _ _

#print axioms translation
end Mask
end Cyclic.Orders.NearFour
end
