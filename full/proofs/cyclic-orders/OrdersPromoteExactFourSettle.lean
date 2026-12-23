import OrdersPromoteExactFourPotential
import OrdersPromoteExactFourTrace

/-! Bounding the potential before the stochastic experiment. Updates
may respond to every admissible pool, without exposing their labels. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype I] {μ : Law I} {A : I → Set G}
  {V Z C : Set G} {b J n e c R : ℕ} {τ δ : ℝ}

lemma Trace.id (hv : SymmZero V) (R e c : ℕ) : Trace R e c V V :=
  fun N _ => HalvingCover.single (sums_order hv.1 (Nat.le_mul_of_pos_right _ (by positivity)))

lemma Trace.more {f g : ℕ} (h : Trace R e c Z V) (hv : SymmZero V) (he : e ≤ f)
    (hc : c ≤ g) : Trace R f g Z V := by
  intro N hn
  have ht := Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  exact (h _ (ht.trans hn)).mono Set.Subset.rfl (sums_order hv.1 ht) hc

def potentialAt (μ : Law I) (A : I → Set G) (h : ℕ) (Z : Set G) :=
  μ.avg fun i => (cost (sums h (A i)) Z : ℝ)

def overlapCost (μ : Law I) (A : I → Set G) (b : ℕ) (Z C : Set G) :=
  μ.avg fun i => (cost (sums b (A i) ∩ C) (sums 2 Z) : ℝ)

def Settled (μ : Law I) (A : I → Set G) (b R e c : ℕ) (τ : ℝ) (Z : Set G) :=
  ∀ C : Set G, SymmZero C → Z ⊆ C → Trace R e c (sums 4 C) Z →
    overlapCost μ A b Z C ≤ τ

lemma potential_decrease (ha : ∀ i, SymmZero (A i)) (hf : ∀ i, (A i).Finite)
    (hv : SymmZero V) (hc : SymmZero C) (hv' : V ⊆ C) (n : ℕ) :
    potentialAt μ A (2^n*b) (sums 4 C) + overlapCost μ A b V C ≤
      potentialAt μ A (2^(n+1)*b) V := by
  rw [potentialAt,overlapCost,← Law.avg_add,pow_succ',Nat.mul_assoc,two_mul]
  apply μ.avg_mono
  intro i _
  rw [← Nat.cast_add,Nat.cast_le]
  exact potential (ha i) (hf i) hv hc hv' (Nat.le_mul_of_pos_left _ (by positivity))

theorem settle (ha : ∀ i, SymmZero (A i)) (hf : ∀ i, (A i).Finite)
    (hv : SymmZero V) (ht : 0 ≤ τ) (h : potentialAt μ A (2^n*b) V ≤ n*τ) (R e c : ℕ) :
    ∃ Z : Set G, SymmZero Z ∧ V ⊆ Z ∧ Trace R (n*e) (n*c) Z V ∧
      Settled μ A b R e c τ Z := by
  induction n generalizing V with
  | zero =>
    refine ⟨V,hv,Set.Subset.rfl,Trace.id hv _ _ _,?_⟩
    intro C _ _ _
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul] at h
    refine le_trans (b := potentialAt μ A b V) ?_ (h.trans ht)
    apply μ.avg_mono
    intro i _
    exact Nat.cast_le.mpr (cost_mono (sums_finite (hf i) _) hv.1
      Set.inter_subset_left (sums_single hv.1 (by decide)))
  | succ n ih =>
    by_cases hs : Settled μ A b R e c τ V
    · exact ⟨V,hv,Set.Subset.rfl,Trace.id hv _ _ _,hs⟩
    unfold Settled at hs
    push Not at hs
    obtain ⟨C,hC,hv',htr,hbad⟩ := hs
    have hdrop := potential_decrease (μ := μ) (b := b) ha hf hv hC hv' n
    have hnext : potentialAt μ A (2^n*b) (sums 4 C) ≤ n*τ := by
      rw [Nat.cast_succ,add_mul,one_mul] at h
      linarith only [h,hdrop,hbad]
    obtain ⟨Z,hZ,hsub,hz,hh⟩ := ih (hC.iter _) hnext
    refine ⟨Z,hZ,hv'.trans ((sums_single hC.1 (by decide)).trans hsub),?_,hh⟩
    rw [Nat.succ_mul,Nat.succ_mul,add_comm _ e,add_comm _ c]
    exact htr.compose hz

theorem settled_probability (hj : 1 ≤ J)
    (h : Settled μ A b R e c ((J:ℝ)/2 * δ) Z)
    (hc : SymmZero C) (hz : Z ⊆ C) (htr : Trace R e c (sums 4 C) Z) :
    μ.probability (fun i => ¬ cost (sums b (A i) ∩ C) (sums 2 Z) ≤ J/2) ≤ δ := by
  apply le_of_mul_le_mul_left _ (show 0 < (J:ℝ)/2 by positivity)
  rw [Law.probability,← Law.avg_smul]
  refine le_trans ?_ (h C hc hz htr)
  apply μ.avg_mono
  intro i _
  split
  next hn =>
    rw [mul_one,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show J ≤ cost (sums b (A i) ∩ C) (sums 2 Z)*2 by omega)
  rw [mul_zero]
  exact Nat.cast_nonneg _

#print axioms settle
#print axioms settled_probability
end Cyclic.Orders.NearFour.Exact.Halve
end
