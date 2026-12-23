import OrdersChartFitted

/-! Move a given stable set to the occupied graph. The fixed
defect value cancels when two endpoints are compared. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open Cube (pr)
variable {I : Type} [Fintype I] [Nonempty I] [NeZero p]
    {Z : ZMod p → Vec r}

lemma common_value {W : Type} (f : I → W) (S : Finset W)
    (hs : S.card ≤ 2^n) (h : ∀ i, f i ∈ S) (P : I → Prop) :
    ∃ u : W, pr P * eps n ≤ pr (fun i => P i ∧ f i = u) := by
  let A := fun u : S => pr (fun i => P i ∧ f i = u.val)
  have hn : Nonempty S := ⟨⟨_,h (Classical.arbitrary I)⟩⟩
  obtain ⟨u,_,hu⟩ := exists_max_image univ A univ_nonempty
  have H : pr P ≤ Counting.size S * A u := by
    refine (Cube.pr_mono ?_).trans (Cube.pr_union_bound (P:=fun u : S => fun i =>
      P i ∧ f i = u.val) (fun j => hu j (mem_univ _)))
    exact fun i hi => ⟨⟨f i,h i⟩,hi,rfl⟩
  have he : Counting.size S ≤ 2^n := by
    rw [Counting.size,Fintype.card_coe]
    exact_mod_cast hs
  refine ⟨u.val,?_⟩
  rw [eps,← div_eq_mul_one_div,div_le_iff₀ (by positivity),mul_comm]
  exact H.trans (mul_le_mul_of_nonneg_right he (Cube.pr_range _).1)

theorem transport (hz : Lifts n Z) (hs : StableGrid n Z) (D : ZMod p × I → Prop) :
    ∃ P : I → ZMod p → Prop, (∀ i x, P i x → D (x,i)) ∧
    pr D * eps n * eps n ≤ pr (fun z : ZMod p × I => P z.2 z.1) ∧
    ∀ i x, P i x → ∀ y, P i y → ∀ v, Realizes Z (x-y) v →
      ‖v‖ ≤ eps n → Z x-Z y = v := by
  obtain ⟨E,hE,he⟩ := hs
  obtain ⟨a,ha⟩ := Catalogue.gain D (fun z t => z.1+t ∈ E)
    (fun z _ => hE.trans_eq (Cube.pr_equiv (Equiv.addLeft z.1) (· ∈ E)).symm)
  obtain ⟨u,hu⟩ := common_value (fun z : ZMod p × I => defect Z (z.1,a))
    (Cube.values (defect Z)) hz.regular (fun z => Cube.value_mem _ (z.1,a))
    (fun z => D z ∧ z.1+a ∈ E)
  refine ⟨fun i x => (D (x,i) ∧ x+a ∈ E) ∧ defect Z (x,a) = u,fun _ _ hx => hx.1.1,
    (mul_le_mul_of_nonneg_right ha (eps_pos _).le).trans hu,?_⟩
  rintro i x ⟨⟨_,hx⟩,h₁⟩ y ⟨⟨_,hy⟩,h₂⟩ v hv hn
  have h := he _ hx _ hy v (by rwa [add_sub_add_right_eq_sub]) hn
  have e := h₁.trans h₂.symm
  simp only [defect] at e
  have eq : Z x-Z y = Z (x+a)-Z (y+a) := by
    rw [← sub_eq_zero] at e
    apply sub_eq_zero.mp
    convert e using 1
    abel
  exact eq.trans h

#print axioms transport
end Cyclic.Orders.Joint.Chart
end
