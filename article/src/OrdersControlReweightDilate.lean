import OrdersControlReweightChart
import OrdersControlNewton

/-!
# Detecting weighted degree along dilated lines

For a rational polynomial in two blocks of variables, the coefficient
of degree n after dilation is a rational weighted word of budget n.
Consequently finite samples on every such line suffice to bound the
weighted degree of the original expression.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Reweight
open Sharp.Balance (Word)
open Polynomial Finset
set_option autoImplicit false
variable {d k n : ℕ} {v : Fin d → ℕ} {g : Vec d → Vec d → ℝ}

def dilate (w : Fin d → ℕ) (x : Vec d) (t : ℝ) : Vec d := fun i => t^(w i) * x i

lemma expansion (w : Fin d → ℕ) (hg : Word v k g) :
    ∃ p : Vec d → Vec d → Polynomial ℝ,
      (∀ x y t, g (dilate w x t) (dilate w y t) = (p x y).eval t) ∧
      ∀ n, Word w n (fun x y => (p x y).coeff n) := by
  induction hg with
  | const q =>
    refine ⟨fun _ _ => C q,fun _ _ _ => (eval_C).symm,fun n => ?_⟩
    by_cases hn : n = 0
    · subst n;simp only [coeff_C_zero];exact Word.const _
    simp only [coeff_C,if_neg hn]
    exact Word.zero
  | @left k f i h ih =>
    obtain ⟨p,he,hp⟩ := ih
    refine ⟨fun x y => X^(w i) * (C (x i) * p x y),fun x y t => ?_,fun n => ?_⟩
    · simp only [he,dilate,eval_mul,eval_X_pow,eval_C,mul_assoc]
    simp only [coeff_X_pow_mul',coeff_C_mul]
    by_cases hi : w i ≤ n
    · simp only [if_pos hi]
      exact (Word.left i (hp (n-w i))).mono (by omega)
    simp only [if_neg hi];exact Word.zero
  | @right k f i h ih =>
    obtain ⟨p,he,hp⟩ := ih
    refine ⟨fun x y => X^(w i) * (C (y i) * p x y),fun x y t => ?_,fun n => ?_⟩
    · simp only [he,dilate,eval_mul,eval_X_pow,eval_C,mul_assoc]
    simp only [coeff_X_pow_mul',coeff_C_mul]
    by_cases hi : w i ≤ n
    · simp only [if_pos hi]
      exact (Word.right i (hp (n-w i))).mono (by omega)
    simp only [if_neg hi];exact Word.zero
  | add _ _ ih ig =>
    obtain ⟨p,hp,hw⟩ := ih
    obtain ⟨q,hq,hv⟩ := ig
    exact ⟨fun x y => p x y+q x y,fun x y t => by simp only [hp,hq,eval_add],
      fun n => by simp only [coeff_add];exact (hw n).add (hv n)⟩
  | mono _ _ ih => exact ih

lemma sample_degree (p : Polynomial ℝ) (k : ℕ)
    (h : ∀ l : ℕ, ∃ f, Period.uni.deg k f ∧
      ∀ j : Fin l, f j.val = p.eval (j.val:ℝ)) : p.natDegree ≤ k := by
  let l := max p.natDegree k + 1
  obtain ⟨f,⟨q,hq,he⟩,hs⟩ := h l
  have h₁ : Function.Injective (fun j : Fin l => (j.val:ℝ)) :=
    Nat.cast_injective.comp Fin.val_injective
  have heq : p = q := eq_of_natDegree_lt_card_of_eval_eq p q h₁
    (fun i => (hs i).symm.trans (he _)) (by rw [Fintype.card_fin];unfold l;omega)
  rwa [heq]

theorem word_of_samples (w : Fin d → ℕ) (hg : Word v k g)
    (h : ∀ x y, ∀ l : ℕ, ∃ f, Period.uni.deg n f ∧ ∀ j : Fin l,
      f j.val = g (dilate w x j.val) (dilate w y j.val)) :
    Word w n g := by
  obtain ⟨p,he,hp⟩ := expansion w hg
  have hd (x y) : (p x y).natDegree ≤ n := by
    apply sample_degree
    intro l
    obtain ⟨f,hf,hv⟩ := h x y l
    exact ⟨f,hf,fun j => (hv j).trans (he _ _ _)⟩
  have hs : g = (fun x y => ∑ i ∈ range (n+1), (p x y).coeff i) := by
    funext x y
    have ht := he x y 1
    have h₁ (z : Vec d) : dilate w z 1 = z := by funext i;simp [dilate]
    rw [h₁,h₁] at ht
    rw [ht]
    conv_lhs => rw [(p x y).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hd x y)),
      eval_finsetSum]
    simp
  rw [hs]
  exact Word.sum (F := fun i x y => (p x y).coeff i) fun i hi =>
    (hp i).mono (Nat.le_of_lt_succ (mem_range.mp hi))

#print axioms word_of_samples
end Cyclic.Orders.Nil.Reweight
