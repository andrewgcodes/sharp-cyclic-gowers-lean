import OrdersPolarCost

/-! Transfer the reclosed measurement at the actual
input scale. The samples and the retained derivative graph
come from the original function. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Reclose (Retraction enlarged insertTop)
open NearFour.Exact (Tracks)
open NearFour.Exact.Periods (dot)
open Polarize (letters opened external opening)
variable {S} {A B t m : ℕ} {K : ∀ j, Submodule ℝ (Vec (S.newWidth j))}
    {R : ∀ j, Retraction (K j)} {ω : Fin m → Vec (S.q+S.width)}
    {ξ : Point (ZMod p) → ZMod p}
open Tall (labelExp wordExp)
open Gowers
open Gowers.Glue (unit)
open Cyclic.Orders.Flag (phase der X)
open Polarize (active withClock diagonalCost transfer_triple)
variable [Tall.Scale] {C L : ℕ}


variable [Fact (Nat.Prime p)] {f : ZMod p → ℝ}
  {E : Cyclic.Orders.Flag.X p 3 → Prop} {η : Cyclic.Orders.Flag.X p 3 → ZMod p}

set_option maxHeartbeats 3600000 in
theorem Sheet.Fractional.transfer (hp : 3 < p) (ht : 2 ≤ t) (hf : unit f)
    (h : Triple (Spectrum.cost 2*(A*t^labelExp)) f E η)
    (hD : ∀ z, D z → E (toSteps p z)) (hd : eps (B*t^labelExp) ≤ pr D)
    (hS : S.Bounded D (L*t^labelExp) (L*t^wordExp) (L*t^(2*labelExp+2)) (L*t^(3*labelExp)))
    (hw : S.q+S.width+m ≤ C*t^(2*labelExp+2))
    (hc : S.Reclosed ω K R D (fun x => ((η (toSteps p x)).val:ℝ)/p) (2^(C*t^labelExp)))
    (hs : S.Fractional K R B t D) :
    let j := measurementCost A B C L*t^labelExp
    ∃ (H : S.Expansions K R B t D) (b : Vec (S.q+S.width+m)) (u : Cyclic.Orders.Flag.X p 3)
      (v : Fin (copiesDiag 3) → ZMod p) (T : Cyclic.Orders.Flag.X p 3 → Prop) (ζ : Cyclic.Orders.Flag.X p 3 → ZMod p),
    eps (diagonalCost 3*j) ≤ pr T ∧ ∀ x, T x →
      active (D ∘ (toSteps p).symm) u v (commonSlope 3) x ∧
      eps (diagonalCost 3*j) ≤ ‖hat (der (fun y => (f y:ℂ)) x) (ζ x)‖ ∧
      Tracks (letters p b) (0 : Fin 0 → ZMod p) (2^(diagonalCost 3*j))
        (phase (fun z => withClock 0 (S.openedAt H b ((toSteps p).symm z))
          (S.outside ((toSteps p).symm z))) u v (commonSlope 3) x) (ζ x) := by
  intro j
  obtain ⟨hj,h₁,h₂,h₃,h₄⟩ := measurement_cost A B ht hw hS.wordRank
  obtain ⟨H,b,hb⟩ := hs.measure (ξ:=fun z => η (toSteps p z)) hS hc
  have hu : Bdd (fun y => (f y:ℂ)) := fun y => by simpa using hf y
  have hclock : letters p b 0 = 1 := by simp only [letters,Fin.cons_zero]
  let χ : Fin 0 → ZMod p := 0
  refine ⟨H,b,transfer_triple (χ:=χ) hp hj h₃ hu h hD ((eps_le h₁).trans hd)
    h₂ hclock (S.openedAt H b) S.outside ?_⟩
  intro x hx y l w hl hw'
  obtain ⟨z,hz⟩ := hb χ x hx y l w hl hw'
  exact ⟨z,hz.trans (mul_le_mul_of_nonneg_right h₄ ((norm_nonneg l).trans (le_max_left _ _)))⟩

#print axioms Sheet.Fractional.transfer

end Cyclic.Orders.Joint.Response
end
