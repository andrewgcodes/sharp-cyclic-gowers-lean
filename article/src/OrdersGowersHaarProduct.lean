import OrdersGowersHaarFaces
import GowersCS

/-! Split the signed cube product into a lower product and the
conjugate of the upper product, retaining the order of all other bits. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


lemma productAt_continuous {F : Vertex a → G.Space → ℂ} (hF : ∀ w, Continuous (F w)) :
    Continuous (G.productAt F) := by
  apply continuous_finsetProd
  intro w _
  unfold Gowers.twist
  split
  · exact (hF w).comp (continuous_apply _)
  · exact Complex.continuous_conj.comp ((hF w).comp (continuous_apply _))

lemma productAt_measurable {F : Vertex a → G.Space → ℂ} (hF : ∀ w, Measurable (F w)) :
    Measurable (G.productAt F) := by
  apply Finset.measurable_fun_prod
  intro w _
  unfold Gowers.twist
  split
  · exact (hF w).comp (measurable_pi_apply _)
  · exact Complex.continuous_conj.measurable.comp ((hF w).comp (measurable_pi_apply _))

lemma productAt_bounded {F : Vertex a → G.Space → ℂ} {C : Vertex a → ℝ}
    (hb : ∀ w x, ‖F w x‖ ≤ C w) (q : Vertex a → G.Space) :
    ‖G.productAt F q‖ ≤ ∏ w, C w := by
  rw [productAt,norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun w _ => by
    rw [Gowers.norm_twist]
    exact hb w _

lemma productAt_memLp {F : Vertex a → G.Space → ℂ} (hF : ∀ w, Measurable (F w))
    (hb : ∀ w, ∃ C : ℝ, ∀ x, ‖F w x‖ ≤ C) :
    MemLp (G.productAt F) 2 (G.haarCubes a) := by
  choose C hC using hb
  exact MemLp.of_bound (G.productAt_measurable hF).aestronglyMeasurable
    (∏ w, C w) (Eventually.of_forall (G.productAt_bounded hC))

lemma productAt_unit {F : Vertex a → G.Space → ℂ}
    (hb : ∀ w x, ‖F w x‖ ≤ 1) (q : Vertex a → G.Space) : ‖G.productAt F q‖ ≤ 1 := by
  simpa only [prod_const_one] using G.productAt_bounded (C := fun _ => 1) hb q

variable (i : Fin (a+1))

lemma productAt_split (F : Vertex (a+1) → G.Space → ℂ) (x : Vertex (a+1) → G.Space) :
    G.productAt F x = G.productAt (side₀ i F) (side₀ i x) *
      conj (G.productAt (side₁ i F) (side₁ i x)) := by
  have he : (univ : Finset (Vertex (a+1))) = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ i),powerset_univ]
  unfold productAt
  rw [he,prod_powerset_insert (notMem_erase i _),face_index,prod_map,prod_map,map_prod]
  congr 1
  · apply prod_congr rfl
    intro w _
    change Gowers.twist (lower i w).card (F (lower i w) (x (lower i w))) = _
    rw [lower_card]
    rfl
  · apply prod_congr rfl
    intro w _
    change Gowers.twist (upper i w).card (F (upper i w) (x (upper i w))) = _
    rw [upper_card,Gowers.twist_succ]
    rfl

lemma mixed_split (F : Vertex (a+1) → G.Space → ℂ) :
    G.mixed (a+1) F = ∫ x, G.productAt (side₀ i F) (side₀ i x) *
      conj (G.productAt (side₁ i F) (side₁ i x)) ∂G.haarCubes (a+1) :=
  integral_congr_ae (Eventually.of_forall (G.productAt_split i F))

section
variable {Y : Type} (F : Vertex (a+1) → Y)

lemma side₀_erase : side₀ i (fun w => F (w.erase i)) = side₀ i F := by
  funext w
  exact congrArg F (erase_eq_of_notMem (lower_omit i w))

lemma side₁_erase : side₁ i (fun w => F (w.erase i)) = side₀ i F := by
  funext w
  exact congrArg F (erase_insert (lower_omit i w))

lemma side₀_insert : side₀ i (fun w => F (insert i w)) = side₁ i F := rfl

lemma side₁_insert : side₁ i (fun w => F (insert i w)) = side₁ i F := by
  funext w
  exact congrArg F (insert_idem _ _)
end

#print axioms productAt_split
#print axioms mixed_split

end Cyclic.Orders.Nil.Model
end
