import OrdersPolarUnits

/-! The measured phase of the genuine graph has
one internal coefficient list for every retained triple. The
external character remains a function of the original table. -/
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


variable [Tall.Scale]

def Sheet.openedAt (S : Sheet p) {K : ∀ i, Submodule ℝ (Vec (S.newWidth i))}
    {R : ∀ j, Retraction (K j)} (C : S.Expansions K R B t D)
    (b : Vec (S.q+S.width+m)) (x : Point (ZMod p)) :=
  opened (S.ratio * (S.pure x).1) b
    (insertTop m (Reclose.model S.mixedTop (S.bare x) (S.expanded C x)))

set_option maxHeartbeats 2600000 in
theorem Sheet.Fractional.measure [NeZero p] (hs : S.Fractional K R B t D)
    (h : S.Bounded D n r q a)
    (hc : S.Reclosed ω K R D (fun x => ((ξ x).val:ℝ)/p) (2^A)) :
    ∃ (C : S.Expansions K R B t D) (b : Vec (S.q+S.width+m)),
      ∀ {d : ℕ} (χ : Fin d → ZMod p) x, D x →
      Tracks (letters p b) χ ((2*((S.q+S.width+m:ℕ):ℝ)+S.a)*2^(n+A))
        (S.openedAt C b x) (ξ x - S.outside x) := by
  obtain ⟨C,hC⟩ := hs.substitute hc
  obtain ⟨b,hb⟩ := Fraction.dot_of_linear (S.ratio • enlarged S.fullMap ω)
  have hb' (e) : dot b e = S.ratio * enlarged S.fullMap ω e := hb e
  refine ⟨C,b,?_⟩
  intro d χ x hx
  obtain ⟨e,he,hu,hi⟩ := hC x hx
  have he' := Sheet.frequency_units (ξ:=ξ) h.pos hb' hu
  have hv : ‖e‖ ≤ (2:ℝ)^(n+A) := he.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  refine opening χ he' hv hi ?_
  intro i
  have hz : |(S.word x i:ℝ)| ≤ (2:ℝ)^n := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast h.side _ i
  exact hz.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))

#print axioms Sheet.Fractional.measure

end Cyclic.Orders.Joint.Response
end
