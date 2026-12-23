import OrdersDenomTorusMean

/-! Fix a single translated grid approximating the original event
and all of its restrictions to arbitrary subsets of the finite label
range. The restriction eventually returned need not be known yet. -/

noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp UnitAddTorus Finset
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {X H : Type} [AddCommGroup X] [AddCommGroup H] {J n t : ℕ}

namespace GridTest

theorem smaller {a b : ℕ} (h : a ≤ b) : eps b ≤ eps a :=
  div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem slack {a b : ℕ} (h : a < b) : 2 * eps b ≤ eps a := by
  have he : 2 * eps (a+1) = eps a := by
    rw [eps,eps,pow_succ]
    field_simp
  exact (mul_le_mul_of_nonneg_left (smaller h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq he

variable [MeasurableSpace X] (m : Measure X)

theorem sample_labels (hs : Samples m)
    (E : Args J X → Prop) (γ : Args J X → Z t) (hE : MeasurableSet {a | E a})
    (hγ : Measurable γ) (hf : (Set.range γ).Finite) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (b : H →+ X) (u : Args J X),
      ∀ V : Set (Z t), |Cube.pr (fun a => E (chunk b u a) ∧ γ (chunk b u a) ∈ V)
          - (law m J).real {a | E a ∧ γ a ∈ V}| ≤ δ := by
  let A := Set.range γ
  let _ : Fintype A := hf.fintype
  let S := fun P : Set A => {a | E a ∧ γ a ∈ Subtype.val '' P}
  have hS (P) : MeasurableSet (S P) :=
    hE.inter (hγ (Set.to_countable (Subtype.val '' P)).measurableSet)
  obtain ⟨Y,hY,hy,b,u,h⟩ := hs J S hS δ hδ
  refine ⟨Y,hY,hy,b,u,fun V => ?_⟩
  let P := (Subtype.val : A → Z t) ⁻¹' V
  have he : S P = {a | E a ∧ γ a ∈ V} := by
    ext a
    constructor
    · rintro ⟨ha,y,hy,hya⟩
      exact ⟨ha,hya ▸ (show y.val ∈ V from hy)⟩
    · rintro ⟨ha,hb⟩
      exact ⟨ha,⟨γ a,Set.mem_range_self a⟩,hb,rfl⟩
  have hh := h P
  rw [he] at hh
  exact hh

theorem sample_event (hs : Samples m)
    (E : Args J X → Prop) (γ : Args J X → Z t) (hE : MeasurableSet {a | E a})
    (hγ : Measurable γ) (hf : (Set.range γ).Finite)
    (he : eps n ≤ (law m J).real {a | E a}) (hn : 2 ≤ n) {c : ℕ} (hc : 1 ≤ c) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (b : H →+ X) (u : Args J X),
      eps (2*n) ≤ Cube.pr (fun a => E (chunk b u a)) ∧
      ∀ V : Finset (Z t), eps (c*(3*n)) ≤
          Cube.pr (fun a => E (chunk b u a) ∧ γ (chunk b u a) ∈ V) →
        eps ((3*c+1)*n) ≤ (law m J).real {a | E a ∧ γ a ∈ V} := by
  have hn' : n < 2*n := by omega
  have hc' : c*(3*n) < (3*c+1)*n := by rw [add_mul,mul_comm 3 c,mul_assoc]; omega
  have hle : 2*n ≤ (3*c+1)*n := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨Y,hY,hy,b,u,h⟩ := sample_labels m hs E γ hE hγ hf (eps ((3*c+1)*n))
    (by unfold eps; positivity)
  refine ⟨Y,hY,hy,b,u,?_,?_⟩
  · have hs₀ := (abs_le.mp (h Set.univ)).1
    simp only [Set.mem_univ,and_true] at hs₀
    linarith only [he,hs₀,smaller hle,slack hn']
  · intro V hV
    have hs₁ := (abs_le.mp (h (V : Set (Z t)))).2
    simp only [Finset.mem_coe] at hs₁
    linarith only [hV,hs₁,slack hc']

#print axioms sample_labels
#print axioms sample_event
end GridTest
end Cyclic.Orders.Toral
end
