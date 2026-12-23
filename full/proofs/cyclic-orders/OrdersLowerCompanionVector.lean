import OrdersLowerCompanionRate
import OrdersGowersCompanion
import OrdersPartnersCompanion
import OrdersOrderedCompanion

/-! Exactness on each internal cube and full rank on each popular
subset hold for the same vector of monomials. A single packing
functional transfers this rank obstruction to a scalar label. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {t m S k K r : ℕ} {C : ℝ} {H : Type} [AddCommGroup H] [Fintype H]

theorem GridEmbedding.vector (g : GridEmbedding (t*m) S H) (ht : 0 < t) (hm : 0 < m)
    (hS : 0 < S) (hbig : (t:ℝ) * (largeK (t+1) (t*m):ℝ)^C < S)
    (hlo : (4*S)^(t*m) ≤ Fintype.card H)
    (hhi : Fintype.card H ≤ 2*(4*S)^(t*m)) :
    VectorExample (t+1) C (largeK (t+1) (t*m)) g.A (fun x => label t m (g.digits x)) := by
  refine ⟨g.cube_count _ hhi,g.exact,?_⟩
  intro T hT hpop
  have hc := popular_card T (Nat.mul_pos ht hm) hS (largeK_pos _ _) hbig hlo hpop
  have he := grid_rank ht hm T g.digits
    (fun _ hx _ hy => g.inj (hT _ hx) (hT _ hy)) (fun _ hx => g.bound (hT _ hx)) hc
  rw [he]
  exact target_le ht hm

theorem VectorExample.scalar {A : H → Prop} {q : H → Fin r → ℤ}
    (h : VectorExample k C K A q) (hC : 1 ≤ C) (hK : 0 < K)
    (hA : 0 < (univ.filter A).card) :
    ∃ f : H → ℤ, ScalarExample k C K A f := by
  let U := univ.filter A
  let N := ⌈sideLimit C U.card K⌉₊
  obtain ⟨φ,hφ⟩ := scalar_pack q N
  let f := fun x => φ (q x)
  have hm : 0 < (U.image f).card := card_pos.mpr ((card_pos.mp hA).image f)
  have hN : sideLimit C (U.image f).card K ≤ (N:ℝ) :=
    (sideLimit_mono hC hK hm card_image_le).trans (Nat.le_ceil _)
  refine ⟨f,(fun c hc => scalar_exact φ (h.2.1 c hc)),?_⟩
  intro T hT hp d g L hL hg
  have hle : L ≤ N := Nat.cast_le.mp (hL.trans hN)
  refine (h.2.2 T hT hp).trans (Nat.cast_le.mpr (hφ (fun x => x ∈ T) d g ?_))
  intro x hx
  obtain ⟨z,hz,he⟩ := hg x hx
  exact ⟨z,fun i => (hz i).trans hle,he⟩

#print axioms GridEmbedding.vector
#print axioms VectorExample.scalar
end Cyclic.Orders.Companion
end
