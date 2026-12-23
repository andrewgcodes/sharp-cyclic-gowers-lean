import OrdersApexNearFourMetric
import OrdersApexNearFourHeight

/-! Unit-height realization of a synchronized cubic pattern. Equality
of the quotient labels can be tested separately at all sites. Each
restriction contracts the word metric as well as the chain metric. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil (Model integral axis)
open scoped Classical Matrix
set_option autoImplicit false

namespace Pattern
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pattern ι) (m : ℕ) [NeZero m]

theorem integral_sites (x : Vec (P.dim m)) :
    integral x ↔ ∀ t, integral (P.site m t x) := by
  constructor
  · exact fun hx t => (P.siteHom m t).lattice _ hx
  intro h
  rw [P.matrix_integral]
  intro t i j
  rw [← P.site_matrix m t x]
  exact (P.matrix_integral 1 _).mp (h t) 0 i j

theorem equiv_sites (x y : Vec (P.dim m)) :
    (P.model m).EquivMod x y ↔
      ∀ t, (P.model 1).EquivMod (P.site m t x) (P.site m t y) := by
  constructor
  · exact fun h t => (P.siteHom m t).equiv h
  intro h
  apply (P.integral_sites m _).mpr
  intro t
  change integral ((P.siteHom m t).toFun ((P.model m).mul ((P.model m).inv x) y))
  rw [(P.siteHom m t).mul,(P.siteHom m t).inv]
  exact h t

omit [DecidableEq ι] in
theorem axis_site (t : Fin m) {b : Vec (P.dim m)} (hb : Model.isAxis b) :
    Model.isAxis (P.site m t b) := by
  obtain ⟨i,s,rfl⟩ := hb
  revert i
  refine P.keys m ?_
  intro u a b h
  exact ⟨_,_,P.site_axis m t u h s⟩

theorem word_site (t : Fin m) {x y : Vec (P.dim m)} {r : ℝ}
    (hc : (P.model m).Chain Model.isAxis x y r) :
    ∃ s ≤ r, (P.model 1).Chain Model.isAxis (P.site m t x) (P.site m t y) s := by
  induction hc with
  | refl => exact ⟨0,le_rfl,.refl _⟩
  | @step y r _ b hb ih =>
    obtain ⟨s,hs,h⟩ := ih
    refine ⟨_,add_le_add hs (P.site_norm m t b),?_⟩
    change (P.model 1).Chain Model.isAxis _ ((P.siteHom m t).toFun ((P.model m).mul b y)) _
    rw [(P.siteHom m t).mul]
    exact h.step (P.axis_site m t hb)
  | @back y r _ b hb ih =>
    obtain ⟨s,hs,h⟩ := ih
    refine ⟨_,add_le_add hs (P.site_norm m t b),?_⟩
    change (P.model 1).Chain Model.isAxis _ ((P.siteHom m t).toFun ((P.model m).mul ((P.model m).inv b) y)) _
    rw [(P.siteHom m t).mul,(P.siteHom m t).inv]
    exact h.back (P.axis_site m t hb)

theorem wordDist_site_le (t : Fin m) (x y : Vec (P.dim m)) :
    (P.model 1).wordDist (P.site m t x) (P.site m t y) ≤ (P.model m).wordDist x y := by
  apply le_csInf ((P.model m).word_costs_nonempty x y)
  rintro r ⟨z,hz,he⟩
  obtain ⟨s,hs,h⟩ := P.word_site m t hz
  exact le_trans (csInf_le ((P.model 1).costs_bddBelow Model.isAxis _ _)
    ⟨_,h,(P.siteHom m t).equiv he⟩) hs

end Pattern

theorem shear_realization (r s m : ℕ) [NeZero m] :
    (shear r s).dim m ≤ 4*(r+s+1)^2 + m*(r+s+1) ∧
    ((shear r s).model m).step = 3 ∧ ((shear r s).model m).Realized ∧
    ((shear r s).model m).Rationality 1 ∧ ((shear r s).model m).PresentationHeight 1 :=
  ⟨shear_dim r s m,rfl,(shear r s).realized m,(shear r s).heights m⟩

#print axioms Pattern.equiv_sites
#print axioms Pattern.dist_site_le
#print axioms Pattern.wordDist_site_le
#print axioms Pattern.displace
#print axioms shear_realization
end Cyclic.Orders.NearFour
end
