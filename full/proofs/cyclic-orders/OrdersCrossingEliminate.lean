import OrdersCrossingIterate

/-! After as many rotations as tail coordinates, the
output is controlled purely by the original public entries
at the sampled arguments. The private coefficients need
no continuity or approximation hypothesis. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}


variable {I : Type} [Fintype I] [Nonempty I]

def ReadsTable (P : X p (r+2) → I → ℂ) (s : History p) (m J : ℕ)
    (g : X p (r+2) → ℂ) :=
  ∀ (δ : ℝ), 0 ≤ δ → ∀ v w,
    pullCalls s m J (fun x y => ∀ i, ‖P x i - P y i‖ ≤ δ) v w →
    ‖g v - g w‖ ≤ (totalFactor (r+1) m J:ℝ) * δ

theorem TestList.eliminate (L : TestList p (r+1) I) (hf : Bdd f)
    (hj : Fintype.card I ≤ 2^J) (hp : requiredSize (r+1) m J ≤ p)
    (hs : eps m ≤ (𝔼 v, avg f v * conj (L.test v)).re) :
    ∃ s : History p, s.length = r+1 ∧ ∃ g : X p (r+2) → ℂ, Bdd g ∧
      eps (finalCost (r+1) m) ≤ (𝔼 v, avg f v * conj (g v)).re ∧
      ReadsTable L.entry s m J g := by
  obtain ⟨s,hlen,g,hg,hscore,hst⟩ := TestList.iterate hf (r+1) L hj hp hs
  refine ⟨s,hlen,g,hg,hscore,?_⟩
  intro δ hδ v w he
  exact hst δ hδ v w (pull_mono s (fun x y h => L.start_tracks hδ h) he)

omit [Fintype I] [Nonempty I] in
theorem ReadsTable.equal_values {P : X p (r+2) → I → ℂ} {s : History p} {g : X p (r+2) → ℂ}
    (h : ReadsTable P s m J g) {v w : X p (r+2)}
    (he : pullCalls s m J (fun x y => ∀ i, P x i = P y i) v w) :
    g v = g w := by
  have hh := h 0 le_rfl v w (pull_mono s (fun x y he' i => by
    rw [he' i,sub_self,norm_zero]) he)
  rw [mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

#print axioms TestList.eliminate
#print axioms ReadsTable.equal_values

end Cyclic.Orders.Joint.Crossing
end
