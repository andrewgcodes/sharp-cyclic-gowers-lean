import OrdersGowersQualitativeThree
import OrdersCoordDecoder
import OrdersCoordRealize
import OrdersApexPeriod

/-! Transport a chain to the original coordinates
with exactly the same cost. This direction of the metric
inequality preserves the full decoder budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Three
open Nil (Model Vec axis integral)
open Nil.Balance
open U3
open scoped Classical ComplexConjugate NNReal BigOperators
set_option autoImplicit false
variable {d s : ℕ}


variable (G : Coord.Model d) (hw : ∀ i, G.w i ≤ s-1)

lemma legacy_inv (x : Vec d) : (Legacy.model G hw).inv x = G.inv x :=
  (Legacy.model G hw).inv_unique (G.mul_inv x)

lemma legacy_pow (x : Vec d) (n : ℕ) : (Legacy.model G hw).pow x n = G.pow x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nil.Model.pow_succ,Coord.Model.pow_succ,ih]
    rfl

lemma legacy_chain {S : Vec d → Prop} {x y : Vec d} {r : ℝ}
    (h : (Legacy.model G hw).Chain S x y r) : G.Chain S x y r := by
  induction h with
  | refl => exact .refl _
  | step _ hb ih => exact ih.step hb
  | back _ hb ih =>
    rw [legacy_inv]
    exact ih.back hb

lemma legacy_dist (x y : Vec d) : G.dist x y ≤ (Legacy.model G hw).dist x y := by
  apply le_csInf ((Legacy.model G hw).costs_nonempty x y)
  rintro r ⟨z,hz,he⟩
  exact G.dist_le_cost ⟨z,legacy_chain G hw hz,(Legacy.equiv G hw).mp he⟩

theorem legacy_decoder {A L : ℝ} {F : Vec d → ℂ} (hL : 0 ≤ L) (h : G.Decoder A L F) :
    (Legacy.model G hw).Decoder A L F :=
  ⟨h.1,fun x y => (h.2 x y).trans (mul_le_mul_of_nonneg_left (legacy_dist G hw x y) hL)⟩

#print axioms legacy_inv
#print axioms legacy_pow
#print axioms legacy_chain
#print axioms legacy_dist
#print axioms legacy_decoder

end Cyclic.Orders.Joint.Three
end
