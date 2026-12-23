import OrdersNetworkLiftBudget

/-! The one-variable metric lift with arithmetic provenance. A common
power of the input bit parameter controls the number of columns, the
height of their sources and the total cost. The number of tags is a
fixed power of the input alphabet bound. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Coefficients Cube Short.Lift LinearLift
open scoped Classical BigOperators
set_option autoImplicit false

theorem metric_lift :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p e t : ℕ}, 2 ≤ n → Nat.Prime p → 2^(n^50) < p →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V],
      (∀ x : H, p^e • x = 0) → ∀ (B : Balls V), Stable B →
      ∀ (D : Finset V), D.card ≤ 2^n → ∀ f : H → V,
      (∀ x y, ∃ z ∈ D, B.near t (defect f x y - z)) →
      ∃ (W : H → V) (A : Fin (n^C) → V) (z : H → Fin (n^C) → ℚ) (T : H → V),
        (∀ x, f x = W x + Fintype.linearCombination ℚ A (z x) + T x) ∧
        (∀ x y, B.near (n^C*t) (defect W x y)) ∧
        (∀ i, Uses (n^C) D (A i)) ∧ (∀ x i, |z x i| ≤ (2:ℚ)^(n^C)) ∧
        (∀ x y i, ∃ a : ℤ, defect z x y i = (a:ℚ)) ∧
        (∀ x i, ∃ a : ℤ, (p^e : ℕ) • z x i = (a:ℚ)) ∧
        (values T).card ≤ 2^(C*n) ∧ ∀ x, Uses (n^C) D (T x) := by
  refine ⟨700000*6,by decide,?_⟩
  intro n p e t hn hp hlarge H V _ _ _ _ hann B hs D hd f hf
  rw [pow_mul]
  let b := scaled hs t
  obtain ⟨g,T,hT,d,hdim,P,w,hP,hw,hg⟩ :=
    LinearLift.compress hn hp hlarge hann b hd (rescale hf)
  obtain ⟨h₂,h₃,h₄,h₅⟩ := budget hn
  obtain ⟨A,z,hA,hz,hi,hg'⟩ := project b g P w h₂ hdim hP hw hg
  obtain ⟨W,he,hW⟩ := merge g T hT hdim A z hg'
  obtain ⟨U,v,hU,hv,hv',hv''⟩ := pad (hdim.trans h₃) A z (fun i => (hA i).mono h₄) hz hi
  refine ⟨W,U,v,T,fun x => (he x).trans (congrArg (fun u => W x + u + T x) (hv'' x).symm),?_,hU,hv,hv',
    lift_integral hann v hv',?_,?_⟩
  · intro x y
    rw [Nat.mul_comm _ t]
    exact B.mono (Nat.mul_le_mul_left t h₅) (hW x y)
  · exact hT.2.1.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right n (by decide : 360387 ≤ 700000*6)))
  · exact fun x => (hT.1 x).mono ((tag_bound hn).trans h₃)

#print axioms metric_lift
end Cyclic.Orders.Agreement
end
