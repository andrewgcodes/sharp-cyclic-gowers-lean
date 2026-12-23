import OrdersPartnersNearFourCost

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

open Sharp (eps)

lemma one_test (p : Law ω) (m : ω → ι) (P : ω → Law G) (N : Law G) (b : ℝ)
    (h : ∀ i, ∀ U : Law G, (∀ w, 0 < U.mass w → ∃ j, m j = i ∧ 0 < (P j).mass w) →
      N.cost U ≤ b) : p.kH m (test P N) - N.H ≤ b := by
  rw [kH_mix]
  apply avg_of_le
  intro i hi
  apply h i
  intro w hw
  obtain ⟨j,hj,hz⟩ := (p.post m i).bind_support P w |>.mp hw
  exact ⟨j,(p.post_support m hi hj).1,hz⟩

theorem mixture {n b : ℕ} {I J G : Type} [Fintype I] [Fintype J] [Fintype G] [AddCommGroup G]
    (p : Law I) (q : Law J) (E : I × J → Prop) (he : eps n ≤ (p.prod q).probability E)
    (N : Law G) (P : I × J → Law G)
    (h1 : ∀ i, ∀ U : Law G, (∀ w, 0<U.mass w → ∃ j, 0<(P (i,j)).mass w) → N.cost U ≤ (b:ℝ)*n)
    (h2 : ∀ j, ∀ U : Law G, (∀ w, 0<U.mass w → ∃ i, 0<(P (i,j)).mass w) → N.cost U ≤ (b:ℝ)*n) :
    N.cost (((p.prod q).given E).bind P) ≤ ((↑(2*b+1):ℝ)*n) := by
  let ν := (p.prod q).given E
  have hf : ν.kH Prod.fst (test P N) - N.H ≤ (b:ℝ)*n := by
    apply one_test
    intro i U h
    apply h1 i U
    intro w hw
    obtain ⟨⟨i',j⟩,rfl,hj⟩ := h w hw
    exact ⟨j,hj⟩
  have hs : ν.kH Prod.snd (test P N) - N.H ≤ (b:ℝ)*n := by
    apply one_test
    intro j U h
    apply h2 j U
    intro w hw
    obtain ⟨⟨i,j'⟩,rfl,hi⟩ := h w hw
    exact ⟨i,hi⟩
  have hl : N.H ≤ ν.kH (Prod.fst ⊗ᵥ Prod.snd) (test P N) := by
    apply le_trans _ (sub_nonneg.mp (ν.kI_nonneg _ _))
    apply le_avg
    intro i _
    rw [test,conv_comm]
    exact sub_nonneg.mp (N.cost_nonneg _)
  have hmi : ν.MI Prod.fst Prod.snd ≤ n := by
    refine (given_MI p q E (2^n) (by positivity) he).trans ?_
    rw [Real.log_pow]
    exact mul_le_of_le_one_right (by positivity)
      (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hjoint := ν.kH_joint Prod.fst Prod.snd (test P N)
  have heq : N.conv (ν.bind P) = ν.bind (test P N) := by
    rw [conv_comm]
    apply avg_ext
    intro f
    simp [test]
  change N.cost (ν.bind P) ≤ _
  rw [Law.cost,heq]
  push_cast
  linarith only [hf,hs,hl,hmi,hjoint]

#print axioms mixture

end Cyclic.Orders.NearFour.Kernel
end
