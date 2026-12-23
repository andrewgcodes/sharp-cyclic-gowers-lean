import SharpPartnersStarHolder

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] {p : G → ℝ}

private def toggle : Bool ≃ Bool where
  toFun := (!·)
  invFun := (!·)
  left_inv := by intro; simp
  right_inv := by intro; simp

def flip1 : Vertex ≃ Vertex := Equiv.prodCongr toggle (Equiv.refl _)
def flip2 : Vertex ≃ Vertex := Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr toggle (Equiv.refl _))
def flip3 : Vertex ≃ Vertex := Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
  (Equiv.refl _) (Equiv.prodCongr toggle (Equiv.refl _)))
def flip4 : Vertex ≃ Vertex := Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
  (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) toggle))

lemma neighbours (j : Vertex) (z : Param G) :
    coords j z = (point j z,point (flip1 j) z,point (flip2 j) z,point (flip3 j) z,point (flip4 j) z) := by
  have h (a : G) (u : Bool) :
      (if !u then a else 0) = (if u then a else 0) + (if u then -a else a) := by
    cases u <;> simp
  rcases j with ⟨a,b,c,d⟩
  simp only [coords,point,flip1,flip2,flip3,flip4,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
    toggle,Equiv.coe_fn_mk,h,Prod.mk.injEq,true_and]
  repeat' first | exact trivial | constructor | abel

lemma product_identity (p : G → ℝ) (z : Param G) :
    (∏ j, w p j z) = (∏ j, p (point j z)) ^ 5 := by
  simp only [w,neighbours,product,prod_mul_distrib]
  rw [flip1.prod_comp (fun j => p (point j z)),flip2.prod_comp (fun j => p (point j z)),
    flip3.prod_comp (fun j => p (point j z)),flip4.prod_comp (fun j => p (point j z))]
  ring

lemma bound_formula (hp : ∀ x, 0 ≤ p x) (z : Param G) :
    bound p z = ∏ j, (p (point j z)) ^ (5/16:ℝ) := by
  have h (j : Vertex) (_ : j ∈ univ) := hp (point j z)
  rw [bound,product_identity,Real.finsetProd_rpow _ _ h,
    ← Real.rpow_natCast_mul (prod_nonneg h)]
  norm_num

lemma bound_nn (hp : ∀ x, 0 ≤ p x) (z : Param G) : 0 ≤ bound p z :=
  Real.rpow_nonneg (prod_nonneg (fun j _ => w_nn hp j z)) _

variable [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]

@[fun_prop] lemma measurable_bound (hp : Measurable p) : Measurable (bound p) :=
  (Finset.measurable_fun_prod univ (fun j _ => measurable_w hp j)).pow_const _

lemma Base.bound_ok {m : Measure G} (h : Base m p) : Admissible m p (bound p) :=
  ⟨measurable_bound h.meas,ae_of_all _ (bound_nn h.nn),Filter.EventuallyLE.rfl⟩

#print axioms bound_formula

end Cyclic.Sharp.Star
end
