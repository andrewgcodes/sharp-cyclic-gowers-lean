import OrdersSeedReal

/-! The complex reduction chooses at most a conjugation
of the same two guarded factors. In particular the reduction
never adds an independent second pair of charts. -/
noncomputable section
namespace Cyclic.Orders.Joint.Seed
open Finset Gowers
open NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p d r A B n m : ℕ}


theorem complex_charts (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℂ},
      Bdd f → eps (A*t^8) ≤ U 4 f →
      ∃ g, Signed (C*(t^8)^2) (C*t^8) g ∧ eps (C*t^8) ≤ corr f g := by
  obtain ⟨C,hC,h⟩ := real_charts (A+1) (by omega)
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨P,hP⟩ := h t ht
  refine ⟨P,?_⟩
  intro p _ hp f hf hu
  let R := fun g : ZMod p → ℂ => Signed (C*(t^8)^2) (C*t^8) g
  have hr (g : ZMod p → ℝ) (hg : Glue.unit g)
      (hm : eps (A*t^8) / 2 ≤ U 4 (fun x => (g x:ℂ))) :
      ∃ u, R u ∧ eps (C*t^8) ≤ corr (fun x => (g x:ℂ)) u := by
    have hs : eps ((A+1)*t^8) ≤ eps (A*t^8) / 2 := by
      rw [Nat.succ_mul,show eps (A*t^8)/2 = eps (A*t^8+1) by rw [eps,eps,pow_succ (2:ℝ) (A*t^8),div_div]]
      exact eps_le (Nat.add_le_add_left (Nat.one_le_pow 8 t (by omega)) _)
    obtain ⟨u,hb,hc⟩ := hP hp hg (hs.trans hm)
    exact ⟨u,Or.inl hb,hc⟩
  have hc (g : ZMod p → ℂ) (h : R g) : R (fun x => conj (g x)) :=
    Signed.conjugate h
  exact real_reduction 4 hr hc hf hu

#print axioms complex_charts

end Cyclic.Orders.Joint.Seed
end
