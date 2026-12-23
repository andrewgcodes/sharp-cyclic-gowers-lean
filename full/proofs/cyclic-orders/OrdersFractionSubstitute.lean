import OrdersFractionExpansion

/-! Substitute on the actual triple graph while
retaining the same corrected top vector, scalar readout,
external table and ordinary lifts. -/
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
open Refine (shadow)
open TripleSlope (turn)
open Return.Anchored.Plan.Packet (point)
open Reclose (Retraction)
open Tall (labelExp wordExp entropyExp)
variable {S} [Tall.Scale] {i : Fin 3} {E : Point (ZMod p) → Prop} {A B t : ℕ}
    {W : Submodule ℝ (Vec r)} {P : Opposite p r} {J : Retraction W}
open NearFour (BiAffine)
open NearFour.Exact
open NearFour.Exact.KernelGrid (cast)
open NearFour.Exact.Periods (dot)
open NearFour.Exact.BothAxes (plus eval_plus)


open Reclose (enlarged insertTop)

variable {K : ∀ j, Submodule ℝ (Vec (S.newWidth j))}
    {R : ∀ j, Retraction (K j)} {m : ℕ} {ω : Fin m → Vec (S.q+S.width)}

abbrev Sheet.Expansions (S : Sheet p) (K : ∀ j, Submodule ℝ (Vec (S.newWidth j)))
    (R : ∀ j, Retraction (K j)) (B t : ℕ) (D : Point (ZMod p) → Prop) :=
  ∀ j, (S.slope j).lower.Expansion (R j) B t D j

def Sheet.expanded (S : Sheet p) {K : ∀ j, Submodule ℝ (Vec (S.newWidth j))}
    {R : ∀ j, Retraction (K j)} (H : S.Expansions K R B t D) (x : Point (ZMod p)) :=
  S.stack (fun i j => S.coarseSlot (entry i x) j •
    (S.old i).base (companion i x).1 (companion i x).2)
    (fun i j => S.X (entry i x) j • (H i).value (companion i x))

lemma Sheet.expanded_eq (H : S.Expansions K R B t D) {x : Point (ZMod p)} (hx : D x) :
    S.expanded H x = S.repaired K R x := by
  unfold expanded repaired
  congr 1
  funext i j
  rw [(H i).actual x hx]

theorem Sheet.Fractional.substitute {h : ℝ} (hs : S.Fractional K R B t D)
    (hc : S.Reclosed ω K R D F h) :
    ∃ H : S.Expansions K R B t D,
      ∀ x, D x → ∃ e : Vec (S.q+S.width+m), ‖e‖ ≤ h ∧
        enlarged S.fullMap ω e + S.table x = S.target F x ∧
        integral (e - insertTop m (Reclose.model S.mixedTop (S.bare x) (S.expanded H x))) := by
  let H : S.Expansions K R B t D := fun i => Classical.choice ((hs i).expand)
  refine ⟨H,fun x hx => ?_⟩
  rw [Sheet.expanded_eq H hx]
  exact hc x hx

#print axioms Sheet.expanded_eq
#print axioms Sheet.Fractional.substitute

end Cyclic.Orders.Joint.Response
end
