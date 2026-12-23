import OrdersLayersNearFourVariance
import OrdersMomentsNearFourDefs
import OrdersPeel

/-! One seed works simultaneously for the selector on a positive
fraction of the designated fibres. The tested observables include
both scores and squared distances. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Sweep
open Finset Gowers Gowers.Glue Selector
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p T m n : ℕ} [Fact (Nat.Prime p)]
  {I : Type} [Fintype I]

def length (m n : ℕ) := 2^(2*m + 40 + 4*n)

instance (m n : ℕ) : NeZero (length m n) := ⟨by unfold length; positivity⟩

lemma sample_budget (hm : Fintype.card I ≤ 2^m) (n : ℕ) :
    Counting.size (I ⊕ I × I) * ((16 / (length m n:ℝ)) / ((eps n/100)^2)^2) ≤ 1/4 := by
  have ht : Counting.size (I ⊕ I × I) ≤ 2*(2:ℝ)^(2*m) := by
    rw [Counting.size,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm 2 m,pow_mul]
    have hd : Fintype.card I ≤ (2^m)^2 :=
      hm.trans (Nat.le_self_pow (by decide) _)
    have he : Fintype.card I + Fintype.card I * Fintype.card I ≤ 2*(2^m)^2 := by
      rw [two_mul]
      exact Nat.add_le_add hd (by rw [sq]; exact Nat.mul_le_mul hm hm)
    exact_mod_cast he
  refine (mul_le_mul_of_nonneg_right ht (by unfold eps; positivity)).trans ?_
  unfold length eps
  push_cast
  rw [pow_add,pow_add (2:ℝ),Nat.mul_comm 4 n,pow_mul (2:ℝ) n 4]
  field_simp
  norm_num

theorem adequate_three_quarters {g : ZMod p → ℝ} (hg : unit g)
    {φ : I → ZMod p → ℂ} (hf : ∀ i y, ‖φ i y‖ ≤ 1)
    (hm : Fintype.card I ≤ 2^m) (ht : length m n ≤ p) :
    3/4 ≤ Cube.pr (fun z : Seed p => Adequate (eps n) g φ (site (T := length m n) z)) := by
  let F : I ⊕ I × I → ZMod p → ℝ := Sum.elim
    (fun i y => g y * (φ i y).re)
    (fun u y => ‖φ u.1 y - φ u.2 y‖^2)
  have hF (i) (x) : |F i x| ≤ 4 := by
    cases i with
    | inl i =>
      change |g x * (φ i x).re| ≤ 4
      rw [abs_mul]
      exact (mul_le_one₀ (hg _) (abs_nonneg _)
        ((Complex.abs_re_le_norm _).trans (hf i x))).trans (by norm_num)
    | inr u =>
      have h : ‖φ u.1 x - φ u.2 x‖ ≤ 2 :=
        (norm_sub_le _ _).trans ((add_le_add (hf _ _) (hf _ _)).trans_eq (by norm_num))
      change |‖φ u.1 x - φ u.2 x‖^2| ≤ 4
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)
  let δ := (eps n/100)^2
  have hp := eps_pos n
  have hδ : 0 < δ := by unfold δ; positivity
  let bad := fun i (z : Seed p) =>
    δ < |(𝔼 l : Fin (length m n), F i (site z l)) - 𝔼 x, F i x|
  have hbad : Cube.pr (fun z => ∃ i, bad i z) ≤ 1/4 :=
    (Cube.pr_union_bound (fun i => chebyshev ht (hF i) hδ)).trans (sample_budget hm n)
  have hgood (z : Seed p) (hz : ¬ ∃ i, bad i z) :
      Adequate (eps n) g φ (site (T := length m n) z) := by
    have he (i) : |(𝔼 l : Fin (length m n), F i (site z l)) - 𝔼 x, F i x| ≤ δ :=
      le_of_not_gt (fun h => hz ⟨i,h⟩)
    have h1 : eps n ≤ 1 := by simpa [eps] using eps_le (Nat.zero_le n)
    have h2 : δ ≤ eps n/100 := sq_le (by positivity) (by linarith)
    exact ⟨fun i => (he (.inl i)).trans h2,fun i j => he (.inr (i,j))⟩
  apply le_trans _ (Cube.pr_mono (fun z (h : ¬ ∃ i, bad i z) => hgood z h))
  have hcomp : Cube.pr (fun z => ¬ ∃ i, bad i z) + Cube.pr (fun z => ∃ i, bad i z) = 1 := by
    rw [pr_expect,pr_expect,← expect_add_distrib]
    convert Fintype.expect_const (ι := Seed p) (1:ℝ) using 1
    apply expect_congr rfl
    intro z _
    by_cases h : ∃ i, bad i z <;> simp [h]
  linarith

lemma common_seed {X : Type} [Fintype X] [Nonempty X]
    (U : X → Prop) (good : X → Seed p → Prop) (hg : ∀ a, 3/4 ≤ Cube.pr (good a)) :
    ∃ z, Cube.pr U * (3/4) ≤ Cube.pr (fun a => U a ∧ good a z) := by
  suffices Cube.pr U * (3/4) ≤ 𝔼 z, Cube.pr (fun a => U a ∧ good a z) by
    obtain ⟨z,_,hz⟩ := exists_le_of_le_expect univ_nonempty this
    exact ⟨z,hz⟩
  simp only [pr_expect]
  rw [expect_mul,expect_comm]
  apply expect_le_expect
  intro a _
  by_cases h : U a
  · simpa only [pr_expect,h,true_and,if_true,one_mul] using hg a
  simp [h]

#print axioms adequate_three_quarters
#print axioms common_seed
end Cyclic.Orders.NearFour.Sweep
end
