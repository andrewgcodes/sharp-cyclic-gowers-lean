import OrdersGowersHaar

/-! Replacement in cube averages. Only the unchanged factors need a
supremum bound when one vertex is replaced by a difference. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {k d : ℕ} (G : Model d) {ε : ℝ}

lemma mixed_one_change (v : Vertex k) (F B : Vertex k → G.Space → ℂ)
    (hc : ∀ w, Continuous (F w)) (hb : ∀ w, Continuous (B w))
    (hu : ∀ w x, ‖F w x‖ ≤ 1) (heq : ∀ w, w ≠ v → F w = B w)
    (he : 0 ≤ ε) (h : ‖G.meanCube k (F v - B v)‖ ≤ ε^(2^k)) :
    ‖G.mixed k F - G.mixed k B‖ ≤ ε := by
  let D := fun w => if w = v then F v - B v else F w
  have hd (w) : Continuous (D w) := by
    unfold D
    split
    · exact (hc v).sub (hb v)
    · exact hc _
  have he' : G.mixed k F - G.mixed k B = G.mixed k D := by
    have hf := (G.productAt_continuous hc).integrable_of_hasCompactSupport
      (μ := G.haarCubes k) (.of_compactSpace _)
    have hg := (G.productAt_continuous hb).integrable_of_hasCompactSupport
      (μ := G.haarCubes k) (.of_compactSpace _)
    rw [mixed,mixed,mixed,← integral_sub hf hg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    let P (U : Vertex k → G.Space → ℂ) :=
      ∏ w ∈ univ.erase v, Gowers.twist w.card (U w (q w))
    have eqB : P B = P F := by
      refine prod_congr rfl fun w hw => ?_
      rw [heq w (mem_erase.mp hw).1]
    have eqD : P D = P F := by
      refine prod_congr rfl fun w hw => ?_
      rw [show D w = F w from if_neg (mem_erase.mp hw).1]
    have eq (U) : G.productAt U q = Gowers.twist v.card (U v (q v)) * P U :=
      (mul_prod_erase _ _ (mem_univ _)).symm
    change G.productAt F q - G.productAt B q = G.productAt D q
    rw [eq,eq,eq,eqB,eqD,← sub_mul,show D v = F v - B v from if_pos rfl,Pi.sub_apply]
    unfold Gowers.twist
    split <;> simp
  rw [he']
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) he (show (2:ℕ)^k ≠ 0 by positivity)).mp
  refine (G.mixed_cs k hd).trans ?_
  rw [← mul_prod_erase _ _ (mem_univ v)]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
  · apply prod_le_one fun _ _ => norm_nonneg _
    intro w hw
    rw [show D w = F w from if_neg (mem_erase.mp hw).1]
    exact G.meanCube_unit k (hu w)
  · rwa [show D v = F v - B v from if_pos rfl]

theorem mixed_replace (k : ℕ) (F B : Vertex k → G.Space → ℂ)
    (hc : ∀ w, Continuous (F w)) (hb : ∀ w, Continuous (B w))
    (hu : ∀ w x, ‖F w x‖ ≤ 1) (ht : ∀ w x, ‖B w x‖ ≤ 1)
    (he : 0 ≤ ε) (h : ∀ v, ‖G.meanCube k (F v - B v)‖ ≤ ε^(2^k)) :
    ‖G.mixed k F - G.mixed k B‖ ≤ (2:ℝ)^k * ε := by
  let U := fun (S : Finset (Vertex k)) w => if w ∈ S then B w else F w
  have hc' (S w) : Continuous (U S w) := by
    unfold U
    split
    · exact hb _
    · exact hc _
  have ht' (S w x) : ‖U S w x‖ ≤ 1 := by
    unfold U
    split
    · exact ht _ _
    · exact hu _ _
  suffices ∀ S, ‖G.mixed k F - G.mixed k (U S)‖ ≤ (S.card:ℝ) * ε by
    simpa [U,Coord.Vertex] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [U]
  | @insert v S hv ih =>
    have hu' : ‖G.mixed k (U S) - G.mixed k (U (insert v S))‖ ≤ ε := by
      apply G.mixed_one_change v _ _ (hc' S) (hc' _) (ht' S) _ he
      · simpa [U,hv] using h v
      · intro w hw; simp [U,hw]
    rw [card_insert_of_notMem hv,Nat.cast_succ,add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ih hu')

#print axioms mixed_replace
end Cyclic.Orders.Nil.Model
end
