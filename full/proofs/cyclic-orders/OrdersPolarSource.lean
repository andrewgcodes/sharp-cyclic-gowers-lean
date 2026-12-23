import OrdersPolarAtom

/-! Apply the masked estimate to the selected real
triple graph. Return the external character through the
existing clock and keep the original heavy frequency. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
open Cyclic.Orders.Flag.Weights
open Response (Point toSteps)
variable {n : ℕ} [NeZero p] {f : ZMod p → ℝ}
    {E : X p 3 → Prop} {ξ : X p 3 → ZMod p} {D : Point (ZMod p) → Prop}


theorem mark_triple (h : Triple n f E ξ) (hD : ∀ z, D z → E (toSteps p z))
    (hd : eps j ≤ Cube.pr D) (hn : n*2 ≤ j)
    {i : Fin m} (hi : γ i = 1)
    (V : Point (ZMod p) → Vec m →ₗ[ℝ] ℝ) (κ : Point (ZMod p) → ZMod p)
    (ht : ∀ z, D z → Tracks γ χ (2^j) (V z) (ξ (toSteps p z) - κ z)) :
    Strong j (marked (D ∘ (toSteps p).symm) (fun x => (f x:ℂ))) γ χ
      (fun h => withClock i (V ((toSteps p).symm h)) (κ ((toSteps p).symm h))) := by
  let T := D ∘ (toSteps p).symm
  let U := fun a => withClock i (V ((toSteps p).symm a)) (κ ((toSteps p).symm a))
  have hT : eps j ≤ Cube.pr T := hd.trans_eq (Ordered.pr_bij (toSteps p).symm D).symm
  refine hT.trans (Cube.pr_mono ?_)
  intro a ha
  refine (marked_good T _ U a).mpr ⟨ha,?_⟩
  have hh := hD _ ha
  rw [Equiv.apply_symm_apply] at hh
  have hu : Tracks γ χ (2^j) (U a) (ξ a) := by
    apply (clock_tracks hi _ _).mpr
    simpa only [Equiv.apply_symm_apply] using ht _ ha
  exact (eps_le hn).trans ((mass_atom (h.heavy a hh)).trans (single_amount _ _ hu))

#print axioms mark_triple

end Cyclic.Orders.Joint.Polarize
end
