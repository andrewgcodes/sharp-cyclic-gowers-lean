import OrdersBracketNearFourPrefixDefs

/-! A power of the relative size, set to zero below the threshold,
contracts on each update if no large subset has many gentle updates.
This estimate composes directly across both halves of a batch. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace Kernel

namespace Prefix
variable {I Ω V : Type} [Fintype I] [Fintype Ω]
  {m N K j : ℕ} {p : Law I} {μ : Law Ω} {S D : Finset V} {P : I → V → Prop}
  {R : Ω → I → Prop} {ε δ : ℝ}

def score (K N j : ℕ) (D : Finset V) : ℝ :=
  if N ≤ K*D.card then ((K:ℝ) * D.card / N)^j else 0

def cut (P : I → V → Prop) (R : Ω → I → Prop) (D : Finset V) (x : Ω) :=
  D.filter (fun y => ∀ i, R x i → P i y)

def gentle (P : I → V → Prop) (D : Finset V) (ε : ℝ) (i : I) :=
  (1-ε) * D.card ≤ ((D.filter (P i)).card:ℝ)

lemma score_nn (K N j : ℕ) (D : Finset V) : 0 ≤ score K N j D := by
  unfold score; split <;> positivity

lemma score_upper (K N j : ℕ) (D : Finset V) :
    score K N j D ≤ ((K:ℝ) * D.card / N)^j := by
  unfold score; split
  · exact le_rfl
  · positivity

lemma score_le (hN : 0 < N) (K j : ℕ) (D : Finset V) :
    (if N ≤ K*D.card then (1:ℝ) else 0) ≤ score K N j D := by
  unfold score
  split
  · next h =>
      apply one_le_pow₀
      exact (one_le_div (by positivity : (0:ℝ) < N)).mpr (by exact_mod_cast h)
  · exact le_rfl

lemma one_cut (P : I → V → Prop) (D : Finset V) (i : I) :
    cut P (fun i j => i=j) D i = D.filter (P i) := by
  ext
  simp [cut]

omit [Fintype Ω] in
lemma pair_cut (P : I → V → Prop) (R : Ω → I → Prop) (D : Finset V) (x y : Ω) :
    cut P (fun z : Ω × Ω => fun i => R z.1 i ∨ R z.2 i) D (x,y) =
      cut P R (cut P R D x) y := by
  ext z
  simp only [cut,mem_filter]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨⟨h,fun i hi => h' i (Or.inl hi)⟩,fun i hi => h' i (Or.inr hi)⟩
  rintro ⟨⟨h,hx⟩,hy⟩
  exact ⟨h,fun i hi => hi.elim (hx i) (hy i)⟩

lemma step (hε : ε < 1) (j : ℕ)
    (h : N ≤ K*D.card → p.probability (gentle P D ε) ≤ δ) :
    p.avg (fun i => score K N j (D.filter (P i))) ≤
      (δ+(1-ε)^j) * score K N j D := by
  have hn : 0 < 1-ε := by linarith
  by_cases hs : N ≤ K*D.card
  · calc
      _ ≤ p.avg (fun i => ((if gentle P D ε i then (1:ℝ) else 0)+(1-ε)^j) *
          score K N j D) := by
        apply p.avg_mono
        intro i _
        apply (score_upper _ _ _ _).trans
        rw [score,if_pos hs]
        split
        · apply le_trans _ (le_mul_of_one_le_left (by positivity)
            (le_add_of_nonneg_right (pow_nonneg hn.le j)))
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) _
        · next hb =>
            have hm := le_of_not_ge (show ¬(1-ε) * D.card ≤ ((D.filter (P i)).card:ℝ) from hb)
            rw [zero_add,← mul_pow]
            apply pow_le_pow_left₀ (by positivity)
            rw [← mul_div_assoc,mul_left_comm]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [Law.avg_mul,Law.avg_add,Law.avg_const]
        exact mul_le_mul_of_nonneg_right (add_le_add (h hs) le_rfl) (score_nn _ _ _ _)
  rw [score,if_neg hs,mul_zero]
  apply p.avg_of_le
  intro i _
  exact le_of_eq (if_neg (fun hi => hs (hi.trans (Nat.mul_le_mul_left _ (card_filter_le _ _)))))

theorem batch (hb : Batch p μ R m) (hε : ε < 1) (hδ : 0 ≤ δ) (j : ℕ)
    (h : ∀ D ⊆ S, N ≤ K*D.card → p.probability (gentle P D ε) ≤ δ) :
    ∀ D ⊆ S, μ.avg (fun x => score K N j (cut P R D x)) ≤
      (δ+(1-ε)^j)^m * score K N j D := by
  have hn : 0 < 1-ε := by linarith
  induction hb with
  | one =>
    intro D hD
    simp only [one_cut,pow_one]
    exact step hε j (h D hD)
  | @pair Ω _ μ R m _ ih =>
    intro D hD
    rw [Law.avg_prod,pow_add,mul_assoc]
    simp only [pair_cut]
    calc
      _ ≤ μ.avg (fun x => (δ+(1-ε)^j)^m * score K N j (cut P R D x)) :=
        μ.avg_mono (fun x _ => ih _ ((filter_subset _ _).trans hD))
      _ ≤ _ := by
        rw [Law.avg_smul]
        exact mul_le_mul_of_nonneg_left (ih D hD) (by positivity)

theorem rare (hb : Batch p μ R m) (hε : ε < 1) (hδ : 0 ≤ δ) (j : ℕ)
    (hN : 0 < N) (hs : S.card ≤ K*N)
    (h : ∀ D ⊆ S, N ≤ K*D.card → p.probability (gentle P D ε) ≤ δ) :
    μ.probability (fun x => N ≤ K*(cut P R S x).card) ≤
      (δ+(1-ε)^j)^m * ((K:ℝ)^2)^j := by
  have hn : 0 < 1-ε := by linarith
  rw [Law.probability]
  refine (μ.avg_mono (g := fun x => score K N j (cut P R S x)) ?_).trans ?_
  · intro x _
    by_cases h : N ≤ K*(cut P R S x).card <;> simpa only [h,↓reduceIte] using score_le hN K j (cut P R S x)
  apply (batch hb hε hδ j h S (Subset.refl _)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (score_upper _ _ _ _).trans
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < N),sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (Nat.cast_nonneg _)

#print axioms batch
#print axioms rare
end Prefix
end Kernel
end Cyclic.Orders.NearFour
end
