import OrdersGowersSliceReflect

/-! Reflect along all directions. At least one diagonal product has
magnitude as large as the original mixed average. -/
noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Sharp MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false
variable {r a k : ℕ} {M : Twist.IMat r} {B : Vec r → Vec r → ℝ}
  {θ : Z r → ℂ} {F : Vertex a → Vec r → ℂ} {f : Vec r → ℂ}


lemma iterate (ha : 3 ≤ a) (hF : ∀ w, Twist.Conditions M B θ (F w)) (S : Vertex a) :
    ‖mix a F‖^(2^S.card) ≤ ∏ v ∈ S.powerset, ‖mix a (Gowers.restrictFaces S v F)‖ := by
  cases a with
  | zero => omega
  | succ k =>
    induction S using Finset.induction_on generalizing F with
    | empty =>
      have he : Gowers.restrictFaces ∅ ∅ F = F := by funext w; simp [Gowers.restrictFaces]
      simp [he]
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi,pow_succ',pow_mul,prod_powerset_insert hi]
      apply le_trans (pow_le_pow_left₀ (sq_nonneg _) (reflect (by omega) hF i) _)
      rw [mul_pow]
      apply mul_le_mul _ _ (by positivity) (prod_nonneg fun _ _ => norm_nonneg _)
      · apply (ih (F := fun w => F (w.erase i)) (fun w => hF _)).trans_eq
        refine prod_congr rfl fun v hv => ?_
        have hvi : i ∉ v := fun h => hi (mem_powerset.mp hv h)
        have he : Gowers.restrictFaces s v (fun w => F (w.erase i)) =
            Gowers.restrictFaces (insert i s) v F := by
          funext w
          apply congrArg F
          ext j
          by_cases hj : j = i <;> simp [hj,hvi]
        rw [he]
      · apply (ih (F := fun w => F (insert i w)) (fun w => hF _)).trans_eq
        refine prod_congr rfl fun v _ => ?_
        have he : Gowers.restrictFaces s v (fun w => F (insert i w)) =
            Gowers.restrictFaces (insert i s) (insert i v) F := by
          funext w
          apply congrArg F
          ext j
          by_cases hj : j = i <;> simp [hj]
        rw [he]

theorem mix_cs (ha : 3 ≤ a) (hF : ∀ w, Twist.Conditions M B θ (F w)) :
    ‖mix a F‖^(2^a) ≤ ∏ w, ‖mix a (fun _ => F w)‖ := by
  have he (v : Vertex a) : Gowers.restrictFaces univ v F = fun _ => F v := by
    funext w
    apply congrArg F
    ext j
    simp
  simpa only [powerset_univ,card_univ,Fintype.card_fin,he] using iterate ha hF univ

theorem choose_diagonal (ha : 3 ≤ a) (hF : ∀ w, Twist.Conditions M B θ (F w)) :
    ∃ w, ‖mix a F‖ ≤ ‖mix a (fun _ => F w)‖ := by
  obtain ⟨w,_,hw⟩ := exists_max_image univ (fun w => ‖mix a (fun _ => F w)‖) univ_nonempty
  refine ⟨w,?_⟩
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by positivity : (2:ℕ)^a ≠ 0)).mp
  refine (mix_cs ha hF).trans ?_
  apply le_trans (b := ∏ _ : Vertex a, ‖mix a (fun _ => F w)‖)
  · exact prod_le_prod (fun _ _ => norm_nonneg _) hw
  · rw [prod_const,card_univ,Fintype.card_finset,Fintype.card_fin]

#print axioms mix_cs
#print axioms choose_diagonal

end Cyclic.Orders.Nil.Slice
end
