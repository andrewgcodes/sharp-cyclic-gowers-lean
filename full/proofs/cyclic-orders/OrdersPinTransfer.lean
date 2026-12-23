import OrdersPinRow

/-! The projected comparison graph may be different on every
row. Injectivity in the true section is enough for the upper bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {I X Y G : Type} [Fintype I] [Fintype X] [Fintype Y] [AddCommGroup G]
  {y : Y → G} {x : X → G} {F : I → Y → ℂ} {H : I → X → ℂ}
  {active : I → Prop} {u : I → ℝ} {ε : ℝ}

theorem comparison (hy : Function.Injective y) (hu : ∀ i, 0 ≤ u i)
    (ha : ∀ i, 0 < u i → active i) (h : Agrees y x F H active ε)
    (hH : ∀ i, active i → ∀ a, ‖H i a‖ = 1) (hF : ∀ i, active i → ∀ b, ‖F i b‖ = 1)
    (w : I → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    (Fintype.card X:ℝ) * (∑ b, ‖mix u (fun i => w i * F i b)‖^2 - Fintype.card Y * ((∑ i, u i)^2 * ε))
      ≤ (links y x).card * rowEnergy u H := by
  let e := (∑ i, u i)^2 * ε
  let v := fun b => ‖mix u (fun i => w i * F i b)‖^2 - e
  let S := links y x
  let key := fun a b => y b - x a
  have hm (a b) : key a b ∈ S :=
    mem_sub.mpr ⟨_,mem_image_of_mem _ (mem_univ _),_,mem_image_of_mem _ (mem_univ _),rfl⟩
  have hs (d) (hd : d ∈ S) : (∑ a, ∑ b with key a b = d, v b) ≤ rowEnergy u H := by
    obtain ⟨_,hb,_,hc,rfl⟩ := mem_sub.mp hd
    obtain ⟨b₀,_,rfl⟩ := mem_image.mp hb
    obtain ⟨a₀,_,rfl⟩ := mem_image.mp hc
    let c := fun i => w i * F i b₀ * conj (H i a₀)
    have h₁ (i) (hi : 0 < u i) : ‖c i‖ = 1 := by
      unfold c
      rw [norm_mul,norm_mul,Complex.norm_conj,hw,hH i (ha i hi),hF i (ha i hi),one_mul,one_mul]
    refine le_trans ?_ (mix_energy hu H c h₁)
    apply sum_le_sum
    intro a _
    have sub : (univ.filter fun b => key a b = y b₀ - x a₀).card ≤ 1 := by
      apply card_le_one.mpr
      intro b hb b' hb'
      exact hy (sub_left_injective ((mem_filter.mp hb).2.trans (mem_filter.mp hb').2.symm))
    by_cases hne : (univ.filter fun b => key a b = y b₀ - x a₀).Nonempty
    · obtain ⟨b,hb⟩ := hne
      rw [sum_eq_single_of_mem b hb (fun b' hb' hne => (hne
        (card_le_one.mp sub b' hb' b hb)).elim)]
      exact sub_le_iff_le_add.mpr (align hu ha h hH w hw b₀ a₀ b a (mem_filter.mp hb).2)
    rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
    exact sq_nonneg _
  have ht := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul,sum_comm] at ht
  have he (a) : ∑ d ∈ S, ∑ b with key a b = d, v b = ∑ b, v b :=
    sum_fiberwise_of_maps_to (fun b _ => hm a b) v
  simp_rw [he] at ht
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  simp only [v,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at ht
  exact ht

#print axioms comparison
end Cyclic.Orders.Joint.Pin
end
