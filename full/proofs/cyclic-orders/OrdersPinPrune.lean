import OrdersPinExceptions

/-! Only the terminal coordinate needs pruning. A centre at the
initial point will be picked after the codegree estimate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

namespace Degrees
variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

def total (μ : Law A) (ν : Law B) (ρ : Law C) (f : A → B → C → ℝ) :=
  μ.avg fun a => triangle ν ρ (f a)

lemma total_sum (μ : Law A) (ν : Law B) (ρ : Law C) (f : I → A → B → C → ℝ) :
    (∑ i, total μ ν ρ (f i)) = total μ ν ρ (fun a b c => ∑ i, f i a b c) := by
  simp only [total,triangle,Law.avg_sum]

lemma cycle (μ : Law A) (ν : Law B) (ρ : Law C) (f : A → B → C → ℝ) :
    total μ ν ρ f = ρ.avg (fun c => μ.avg fun a => ν.avg fun b => f a b c) := by
  rw [total]
  simp_rw [triangle,ν.avg_swap ρ]
  exact μ.avg_swap ρ _

lemma counts (μ : Law A) (ν : Law B) (f : A → B → ℝ) (z : A → B → I) :
    (∑ i, μ.avg fun a => ν.avg fun b => if z a b = i then f a b else 0) = triangle μ ν f := by
  rw [← Law.avg_sum μ (fun a i => ν.avg fun b => if z a b = i then f a b else 0)]
  refine μ.avg_congr fun a _ => ?_
  rw [← Law.avg_sum ν (fun b i => if z a b = i then f a b else 0)]
  simp

def amount (μ : Law A) (ν : Law B) (f : A → B → C → ℝ)
    (z : A → B → C → I) (c : C) (i : I) :=
  μ.avg fun a => ν.avg fun b => if z a b c = i then f a b c else 0

def keep (μ : Law A) (ν : Law B) (f : A → B → C → ℝ)
    (z : A → B → C → I) (τ : ℝ) (a : A) (b : B) (c : C) :=
  if τ ≤ amount μ ν f z c (z a b c) then f a b c else 0

lemma pruning (μ : Law A) (ν : Law B) (ρ : Law C) (f : A → B → C → ℝ)
    (z : A → B → C → I) {τ : ℝ} (ht : 0 ≤ τ) :
    total μ ν ρ f - Fintype.card I * τ ≤ total μ ν ρ (keep μ ν f z τ) := by
  rw [cycle,cycle,← ρ.avg_const ((Fintype.card I:ℝ) * τ),← Law.avg_sub]
  refine ρ.avg_mono fun c _ => ?_
  have he (i : I) : amount μ ν f z c i - τ ≤
      amount μ ν (keep μ ν f z τ) z c i := by
    have h : amount μ ν (keep μ ν f z τ) z c i =
        if τ ≤ amount μ ν f z c i then amount μ ν f z c i else 0 := by
      by_cases hi : τ ≤ amount μ ν f z c i
      · rw [if_pos hi]
        refine μ.avg_congr fun a _ => ν.avg_congr fun b _ => ?_
        by_cases hz : z a b c = i
        · simp [keep,hz,hi]
        simp [hz]
      rw [if_neg hi,← μ.avg_const 0]
      refine μ.avg_congr fun a _ => ?_
      rw [← ν.avg_const 0]
      refine ν.avg_congr fun b _ => ?_
      by_cases hz : z a b c = i
      · simp [keep,hz,hi]
      simp [hz]
    rw [h]
    split <;> linarith
  have hq := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hq
  have hm (g : A → B → C → ℝ) : ∑ i, amount μ ν g z c i =
      μ.avg (fun a => ν.avg fun b => g a b c) :=
    counts μ ν (fun a b => g a b c) (fun a b => z a b c)
  rw [hm,hm] at hq
  exact hq

#print axioms pruning
end Degrees
end Cyclic.Orders.Joint.Pin
end
