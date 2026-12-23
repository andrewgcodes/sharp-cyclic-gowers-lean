import OrdersControlFlagSize
import OrdersDenomMatrix
import OrdersDenomBalanceMap

/-! A simultaneous masked polynomial observation. The dimension of
each block is fixed before the ambient number of characters is chosen.
Every translate uses the same injection and comparison constants. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Nil Nil.Bin
open Sharp (eps)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Mask

theorem masked (r : ℕ) (hr : 2 ≤ r) : Masked r := by
  let hrep := Bin.representation (M r)
  let d := Tri.dim (Bin.grade (M r))
  obtain ⟨L,hL⟩ := hrep.inverse_lip
  obtain ⟨K,hK,hk⟩ := control r
  obtain ⟨C,hC,hd,hsize,hs⟩ := scale r d (by omega) hK L.coe_nonneg
  refine ⟨C,hC,?_⟩
  intro n p m k _ hn hm U j u γ V ρ w D hj h P α ha
  obtain ⟨J,E,hJ,hE,hp⟩ := rounding (diag P)
  obtain ⟨R,hR,hRn,hrR,hnR,hcost⟩ := hs n hn
  have hmR : (m:ℝ)+1 ≤ R := (add_le_add_left (Nat.cast_le.mpr hm) _).trans hnR
  have hcard := (count_bound (r := r) (by omega) hn hm h.size).trans
    (Nat.mul_le_mul_right _ hsize)
  let e := (Fintype.equivFin (Family r m k)).symm
  intro a
  let y := family U γ a J
  let g := fun i : Fin (Fintype.card (Family r m k)) => hrep.hom.toFun ∘ y (e i)
  refine ⟨_,hcard,fun _ => d,fun _ => hrep.model,g,?_,?_⟩
  · intro i
    refine ⟨hd,hrep.step.le,fun s t v => (hrep.heights.2 s t v).trans (Nat.cast_le.mpr hC),?_,
      hrep.hom.curve (family_curve a (e i))⟩
    intro s t v
    obtain ⟨q,hq,hn,hd'⟩ := hrep.heights.1 s t v
    exact ⟨q,hq,hn.trans hC,hd'.trans hC⟩
  intro x z δ hδ hx
  have hclose (i : Family r m k) : (M r).dist (y i x.val) (y i z.val) ≤ (L:ℝ)*δ := by
    obtain ⟨i,rfl⟩ := e.surjective i
    exact (hL _ _).trans (mul_le_mul_of_nonneg_left (hx i) L.coe_nonneg)
  have hb := family_gap (by omega : 1 ≤ r) hK hk hRn hrR hmR hJ hE hp hj h ha a x z
    (mul_nonneg L.coe_nonneg hδ) hclose
  exact hb.trans (by
    rw [← mul_assoc K,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcost hδ)

#print axioms masked
end Cyclic.Orders.Flag
end
