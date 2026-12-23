import OrdersDropProb
import OrdersDropLinear
import OrdersNetworkDrop

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V] {N M d : ℕ}

lemma partner (A : H → Prop) (B : H → H → Prop) {τ ε : ℝ}
    (hA : pr (fun x => ¬ A x) ≤ τ)
    (hB : pr (fun z : H × H => ¬ B z.1 z.2) ≤ ε) :
    pr (fun a => ¬ ∃ b, A a ∧ A b ∧ A (a+b) ∧ B a b) ≤ 3*τ+ε := by
  let P := fun a => ¬ A a
  let T := fun z : H × H => ¬ ∃ b, A z.1 ∧ A b ∧ A (z.1+b) ∧ B z.1 b
  rw [← pr_pad (fun a => ¬ ∃ b, A a ∧ A b ∧ A (a+b) ∧ B a b) H]
  have hu : T ≤ fun z => P z.1 ∨ P z.2 ∨ P (z.1+z.2) ∨ ¬ B z.1 z.2 := by
    intro z hz
    by_contra! h
    exact hz ⟨z.2,not_not.mp h.1,not_not.mp h.2.1,not_not.mp h.2.2.1,h.2.2.2⟩
  refine (pr_mono hu).trans ((union_bound _ _).trans ?_)
  have hb : pr (fun z : H × H => P z.2) = pr P := by
    rw [pr_pair (fun _ y => P y),Law.avg_const]
  have hc : pr (fun z : H × H => P (z.1+z.2)) = pr P := by
    rw [pr_pair (fun x y => P (x+y))]
    simp only [pr_add,Law.avg_const]
  have h₁ := union_bound (fun z : H × H => P z.2)
    (fun z => P (z.1+z.2) ∨ ¬ B z.1 z.2)
  have h₂ := union_bound (fun z : H × H => P (z.1+z.2)) (fun z => ¬ B z.1 z.2)
  change pr P ≤ τ at hA
  rw [pr_pad]
  linarith only [hb,hc,hA,hB,h₁,h₂]

lemma markov (f : H → ℕ) (hm : 0 < M) (hn : 0 < N)
    (hf : (𝔼 x, (f x:ℝ)) ≤ 12 * (1/(12*(M:ℝ)*N)) * d) :
    pr (fun x => ¬ f x * N ≤ d) ≤ 1/(M:ℝ) := by
  let P := fun x => ¬ f x * N ≤ d
  change pr P ≤ _
  rw [pr_exp,← mul_le_mul_iff_left₀ (show (0:ℝ) < d + 1 by positivity),expect_mul]
  have hb : (𝔼 x, (@ite ℝ (P x) (Classical.propDecidable (P x)) 1 0) * (d+1)) ≤
      (𝔼 x, (f x:ℝ)) * N := by
    rw [expect_mul]
    apply expect_le_expect
    intro x _
    split
    next h =>
      rw [one_mul]
      change ¬ f x * N ≤ d at h
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge h)
    next => rw [zero_mul]; positivity
  refine hb.trans ((mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg N)).trans ?_)
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  field_simp
  linarith

lemma retreat (U : H → Submodule ℚ V) (hd : ∀ x, finrank ℚ (U x) ≤ d)
    (hm : 0 < M) (hn : 0 < N) (A : H → Prop) {τ : ℝ} (hA : pr (fun x => ¬ A x) ≤ τ) :
    ∃ (G : V →ₗ[ℚ] V) (A' : H → Prop),
      finrank ℚ (LinearMap.range (LinearMap.id-G)) ≤ d*(12*M*N) ∧
      pr (fun x => ¬ A' x) ≤ 3*τ+1/(M:ℝ) ∧
      ∀ a, A' a → ∃ (b : H) (J : V →ₗ[ℚ] V) (R : Submodule ℚ V),
        A a ∧ A b ∧ A (a+b) ∧ finrank ℚ R ≤ d/N ∧
        (∀ x ∈ U b, J x = 0) ∧ (∀ x ∈ U (a+b), J x = 0) ∧ ∀ x ∈ U a, (G-J) x ∈ R := by
  obtain ⟨W,hW,hf⟩ := triple U d hd (show 0 < 1/(12*(M:ℝ)*N) by positivity)
  let f := fun z : H × H =>
    defect ((U z.1).map W.mkQ) ((U z.2).map W.mkQ) ((U (z.1+z.2)).map W.mkQ)
  have h := partner A (fun a b => f (a,b)*N ≤ d) hA (markov f hm hn hf)
  obtain ⟨s,hs⟩ := liftQ W
  refine ⟨s.comp W.mkQ,_,hs.trans ?_,h,fun a ha => ?_⟩
  · rw [one_div,div_inv_eq_mul] at hW
    exact_mod_cast hW
  · obtain ⟨b,ha,hb,hc,hd'⟩ := ha
    obtain ⟨J,R,hR,hb',hc',ha'⟩ := dropProject W (U a) (U b) (U (a+b)) s
    exact ⟨b,J,R,ha,hb,hc,Nat.le_div_iff_mul_le hn |>.mpr
      ((Nat.mul_le_mul_right N hR).trans hd'),hb',hc',ha'⟩

end Cyclic.Orders.Drop
end
