import OrdersOrderedMetricSplit
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

open Short Denom.Exact
variable {d : ℕ} [AddCommGroup V]

theorem Cut.small (a : Cut.Split H m r n) {F : Tab m r H (Fin d → ℚ)}
    (hf : ∀ p x z, SmallVec (2^L) (F p x z)) :
    ∀ p x z, SmallVec (2^(diffCost m r*(L+1))) (Cut.applyTo a F p x z) := by
  let P := fun k (v : Fin d → ℚ) => 1 ≤ k ∧ SmallVec (2^(k-1)) v
  have hp : ∀ k u v, P k u → P k v → P (k+k) (u-v) := by
    open Network.RankBound in
      intro k u v hu hv
      obtain ⟨hk,h1⟩ := hu
      obtain ⟨_,h2⟩ := hv
      refine ⟨by omega,?_⟩
      rw [show k+k-1 = (k-1)+(k-1)+1 by omega,sub_eq_add_neg]
      exact (standard _).mp (RBox.add ((standard _).mpr h1) (RBox.neg ((standard _).mpr h2)))
  have h := Cut.point_bound a P hp (l := L+1) (F := F) (fun p x z => ⟨by omega,hf p x z⟩)
  intro p x z
  exact (h p x z).2.bits_mono ((Nat.sub_le _ _).trans
    (Nat.mul_le_mul_right _ (Cut.scale_le m r)))

variable [Module ℚ V] [Nonempty H] {C : Balls V}

theorem Err.difference {T : Tab m r H (Fin d → ℚ)}
    (hT : ∀ p x z, SmallVec (2^L) (T p x z)) (D : (Fin d → ℚ) →ₗ[ℚ] V)
    (h : Err m r n (C.near n) (fun p x z => D (T p x z))) :
    ∃ G : Tab m r H (Fin d → ℚ), E m r (diffCost m r*n) (T-G) ∧
      (∀ p x z, SmallVec (2^(diffCost m r*(L+1))) (G p x z)) ∧
      ∀ p x z, C.near (diffCost m r*n) (D (G p x z)) := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨a,ha⟩ := Cut.kill hg
  refine ⟨_,Cut.discard' a T,Cut.small a hT,?_⟩
  have h' := Cut.near a (F := (fun p x z => D (T p x z)) - g) he
  rw [Cut.apply_sub,ha,sub_zero,← Cut.apply_map a D (fun _ _ => map_sub D _ _)] at h'
  exact h'

end Cyclic.Orders.Coefficients
end
