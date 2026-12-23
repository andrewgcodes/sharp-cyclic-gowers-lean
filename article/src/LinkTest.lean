import LinkDefs
import LinkProduct
import CoordResolution

/-! Closure under affine restriction, conjugation, and pointwise products. -/
noncomputable section
namespace Cyclic.Coord.Test
open Finset Interleaved
set_option autoImplicit false
variable {H K ι : Type} [AddCommGroup H] [AddCommGroup K] {A B : ℕ} {f : H → ℂ}

theorem mono (h : Test A f) (hab : A ≤ B) : Test B f := by
  obtain ⟨d,hd,G,hG,g,hg,F,hF,he⟩ := h
  refine ⟨d,hd.trans hab,G,?_,g,hg,F,hF.mono le_rfl (pow_le_pow_right₀ (by norm_num) hab),he⟩
  intro i j k
  exact (hG i j k).trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hab))

theorem conj (h : Test B f) : Test B (fun x => star (f x)) := by
  obtain ⟨d,hd,G,hG,g,hg,F,hF,he⟩ := h
  refine ⟨d,hd,G,hG,g,hg,fun x => star (F x),⟨fun x => ?_,fun x y => ?_⟩,fun x => congrArg star (he x)⟩
  · simpa only [norm_star] using hF.1 x
  · simpa only [← star_sub,norm_star] using hF.2 x y

theorem restrict (h : Test B f) (φ : K →+ H) (b : H) : Test B (fun x => f (b + φ x)) := by
  obtain ⟨d,hd,G,hG,g,hg,F,hF,he⟩ := h
  exact ⟨d,hd,G,hG,_,hg.comp_add φ b,F,hF,fun _ => he _⟩

lemma product_bound (s : Finset ι) (u v : ι → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) (t : ℝ) (h : ∀ i, ‖u i - v i‖ ≤ t) :
    ‖∏ i ∈ s, u i‖ ≤ 1 ∧ ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤ (s.card : ℝ) * t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    constructor
    · rw [norm_mul]
      exact mul_le_one₀ (hu i) (norm_nonneg _) ih.1
    · let a := ∏ j ∈ s, u j
      let b := ∏ j ∈ s, v j
      change ‖u i * a - v i * b‖ ≤ _
      rw [show u i*a-v i*b = (u i-v i)*a + v i*(a-b) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,add_mul,one_mul,add_comm _ t]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) ih.1).trans (h i))
        ((mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans ih.2)

theorem product [Fintype ι] (f : ι → H → ℂ) (h : ∀ i, Test B (f i)) :
    Test (B + Fintype.card ι * (B+1)) (fun x => ∏ i, f i x) := by
  classical
  unfold Test at h
  choose d hd G hG g hg F hF he using h
  let n := Fintype.card ι
  let b := B + n*(B+1)
  have hB : B ≤ b := Nat.le_add_right _ _
  have hn : n ≤ n*(B+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hL : (n:ℝ) * 2^B ≤ 2^b := by
    rw [show b = B + n*(B+1) from rfl,pow_add,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hn' : n ≤ 2^(n*(B+1)) := hn.trans (Nat.lt_two_pow_self).le
    exact_mod_cast hn'
  refine ⟨dim d,?_,model G,?_,_,polynomial G g hg,
    fun z => ∏ i, F i (read G z i),⟨?_,?_⟩,?_⟩
  · rw [dim_eq]
    calc
      _ ≤ ∑ _ : ι, (B+1) := sum_le_sum fun i _ => (hd i).trans (Nat.le_succ _)
      _ = n*(B+1) := by simp [n]
      _ ≤ _ := Nat.le_add_left _ _
  · intro j k l
    exact (height G hG j k l).trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hB))
  · intro x
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => (hF i).1 _)
  · intro x y
    have hh := (product_bound univ (fun i => F i (read G x i)) (fun i => F i (read G y i))
      (fun i => (hF i).1 _) (fun i => (hF i).1 _) (2^B * (model G).dist x y)
      (fun i => ((hF i).2 _ _).trans
        (mul_le_mul_of_nonneg_left (distance G x y i) (by positivity)))).2
    rw [card_univ,← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hL ((model G).dist_nonneg _ _))
  · intro x
    simp only [read_pack,he]

#print axioms mono
#print axioms conj
#print axioms restrict
#print axioms product
end Cyclic.Coord.Test
