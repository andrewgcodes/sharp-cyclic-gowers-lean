import OrdersUnitsFlagBlurKernel

/-! Lipschitz control of averaged tests on the original finite group.
All factors use the same rescaled characters. The shifts and
the number of characters do not enter the Lipschitz constant. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour.Exact
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

namespace Blur

lemma prod_norm {I : Type} (s : Finset I) {f : I → ℂ} (hf : Bdd f) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hf i)

lemma prod_lip {I : Type} (s : Finset I) {f g : I → ℂ} {R : ℝ} (hf : Bdd f) (hg : Bdd g)
    (h : ∀ i, ‖f i - g i‖ ≤ R) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ (s.card:ℝ) * R := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    calc
      _ = ‖f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f i - g i) * (∏ j ∈ s, g j)‖ :=
        congrArg norm (by ring)
      _ ≤ _ := by
        apply (norm_add_le _ _).trans
        rw [norm_mul,norm_mul]
        exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hf i)).trans ih)
          ((mul_le_of_le_one_right (norm_nonneg _) (prod_norm s hg)).trans (h i))

lemma twist_conj_dist (d : ℕ) (x y : ℂ) :
    ‖twist d (conj x) - twist d (conj y)‖ = ‖x-y‖ := by
  unfold twist
  split <;> simp [← map_sub]

end Blur

def blurCost (d : ℕ) := 2*d*copiesDiag d

variable {p d m n L : ℕ} {U : Fin m → ZMod p} {w : ZMod p → ℝ} {g : X p d → ℂ}

theorem blur_bdd [NeZero p] (hw : Kernel U n L w) (hg : Bdd g) : Bdd (blur w g) := by
  intro x
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  refine (expect_le_expect (g := fun y : X p d => Blur.tensor w y) ?_).trans_eq (Blur.unit hw)
  intro y _
  change ‖(Blur.tensor w y:ℂ) * g (x+y)‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Blur.nn hw y)]
  exact mul_le_of_le_one_right (Blur.nn hw y) (hg _)

theorem blur_lip [NeZero p] (hw : Kernel U n L w) (hg : Bdd g)
    (x y : X p d) {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ i, Bohr U δ (y i-x i)) :
    ‖blur w g x - blur w g y‖ ≤ (d:ℝ) * (2*((2:ℝ)^L*δ)) := by
  have he : blur w g x =
      𝔼 v : X p d, (Blur.tensor w (v+(y-x)):ℂ) * g (y+v) := by
    symm
    refine Fintype.expect_equiv (Equiv.addRight (y-x)) _ _ fun v => ?_
    change (Blur.tensor w _:ℂ) * g _ = (Blur.tensor w (v+(y-x)):ℂ) * g (x+(v+(y-x)))
    rw [show x+(v+(y-x)) = y+v by abel]
  rw [he,blur,← expect_sub_distrib]
  apply (RCLike.norm_expect_le (K:=ℂ)).trans
  have hu := Blur.tensor_l1 hw (z:=y-x) hδ hz
  refine le_trans ?_ hu
  apply expect_le_expect
  intro v _
  change ‖(Blur.tensor w (v+(y-x)):ℂ) * g (y+v) - (Blur.tensor w v:ℂ) * g (y+v)‖ ≤ _
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg _)

theorem blur_diagonal [Fact (Nat.Prime p)] (hw : Kernel U n L w) (hg : Bdd g)
    (c a : X p d) (b : Fin (copiesDiag d) → ZMod p) :
    let f := diagProduct (fun h => conj (blur w g (h+c))) a b
    Bdd f ∧ ∀ (x y : ZMod p) (δ : ℝ), 0 ≤ δ →
      Bohr (fun i => U i * commonSlope d) δ (y-x) →
        ‖f x - f y‖ ≤ (2:ℝ)^(L+blurCost d)*δ := by
  let z := fun (x : ZMod p) (j : Fin (copiesDiag d)) =>
    ((fun i => a i + (commonSlope d * x + b j)) + c : X p d)
  let q := fun x j => twist d (conj (blur w g (z x j)))
  have hq (x) : Bdd (q x) := fun i => by
    rw [show q x i = twist _ _ from rfl,norm_twist,Complex.norm_conj]
    exact blur_bdd hw hg _
  refine ⟨fun x => Blur.prod_norm univ (hq x),?_⟩
  intro x y δ hδ hxy
  have hstep (j : Fin (copiesDiag d)) :
      ‖q x j - q y j‖ ≤ (d:ℝ) * (2*((2:ℝ)^L*δ)) := by
    unfold q
    rw [Blur.twist_conj_dist]
    apply blur_lip hw hg _ _ hδ
    intro i
    have he : z y j i - z x j i = commonSlope d * (y-x) := by
      simp only [z,Pi.add_apply,mul_sub]
      abel
    intro k
    rw [he,← mul_assoc]
    exact hxy k
  apply (Blur.prod_lip univ (hq x) (hq y) hstep).trans
  rw [card_univ,Fintype.card_fin,pow_add]
  have hc : (blurCost d:ℝ) ≤ 2^(blurCost d) := by exact_mod_cast Nat.lt_two_pow_self.le
  calc
    _ = 2^L * (blurCost d:ℝ) * δ := by unfold blurCost; push_cast;ring
    _ ≤ _ := by gcongr

#print axioms blur_bdd
#print axioms blur_lip
#print axioms blur_diagonal
end Cyclic.Orders.Flag
end
