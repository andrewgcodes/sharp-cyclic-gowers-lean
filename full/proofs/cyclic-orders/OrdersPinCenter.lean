import OrdersPinPrune

/-! Extract a single centre. One preferred centre in the
terminal list suffices for each reachable last label. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

namespace Degrees
variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

theorem pick [Nonempty B] [Nonempty I] (ν : Law B) (ρ : Law C)
    (P : B → I → C → Prop) :
    ∃ b i, triangle ν ρ (fun b c => gate (∃ i, P b i c)) ≤
      Fintype.card I * ρ.avg (fun c => gate (P b i c)) := by
  let f := fun b i => ρ.avg fun c => gate (P b i c)
  obtain ⟨⟨b,i⟩,_,h⟩ := exists_max_image (univ : Finset (B × I))
    (fun z => f z.1 z.2) univ_nonempty
  refine ⟨b,i,ν.avg_of_le fun b' _ => ?_⟩
  have hb : ρ.avg (fun c => gate (∃ i, P b' i c)) ≤ ∑ j, f b' j := by
    unfold f
    rw [← Law.avg_sum ρ (fun c j => gate (P b' j c))]
    refine ρ.avg_mono fun c _ => ?_
    have hn (j) (_ : j ∈ univ) : 0 ≤ gate (P b' j c) := by unfold gate;split <;> simp
    by_cases hs : ∃ j, P b' j c
    · obtain ⟨j,hj⟩ := hs
      rw [show gate (∃ i, P b' i c) = 1 from if_pos ⟨j,hj⟩]
      exact le_trans (le_of_eq (show gate (P b' j c) = 1 from if_pos hj).symm)
        (single_le_sum hn (mem_univ j))
    rw [show gate (∃ i, P b' i c) = 0 from if_neg hs]
    exact sum_nonneg hn
  apply hb.trans
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => h (b',j) (mem_univ _))

omit [Fintype I] in
theorem lift_mass (μ : Law A) (ν : Law B) (ρ : Law C)
    (f : A → B → C → ℝ) (hf : ∀ a b c, 0 ≤ f a b c)
    (z : A → B → C → I) (P : C → Prop) (S : A → B → C → Prop)
    {τ : ℝ} (h : ∀ c, P c → ∃ i, τ ≤ amount μ ν f z c i ∧
      ∀ a b, 0 < f a b c → z a b c = i → S a b c) :
    τ * ρ.avg (fun c => gate (P c)) ≤
      total μ ν ρ (fun a b c => if S a b c then f a b c else 0) := by
  rw [cycle,← Law.avg_smul]
  refine ρ.avg_mono fun c _ => ?_
  by_cases hc : P c
  · obtain ⟨i,hi,hS⟩ := h c hc
    rw [show gate (P c) = 1 from if_pos hc,mul_one]
    refine hi.trans (μ.avg_mono fun a _ => ν.avg_mono fun b _ => ?_)
    rcases (hf a b c).eq_or_lt with he|hg
    · simp [← he]
    by_cases hz : z a b c = i
    · rw [if_pos hz, if_pos (hS a b hg hz)]
    rw [if_neg hz]
    split; exacts [hg.le,le_rfl]
  rw [show gate (P c) = 0 from if_neg hc,mul_zero]
  exact μ.le_avg fun a _ => ν.le_avg fun b _ => by split; exacts [hf a b c,le_rfl]

#print axioms pick
#print axioms lift_mass
end Degrees
end Cyclic.Orders.Joint.Pin
end
