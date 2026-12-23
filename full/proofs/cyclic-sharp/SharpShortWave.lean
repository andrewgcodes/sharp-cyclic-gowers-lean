import SharpShortWaveDelta

/-! The affine multiplier on the real cover cancels in a second
difference. This avoids any need for the multiplier itself to descend
to a character on the extension. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory UnitAddTorus Coord
open scoped Classical Matrix ComplexConjugate ENNReal
set_option autoImplicit false
variable {d N s r : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}

namespace Flat
variable (h : p.Flat i)
include h

theorem wave_second (j : Primitive s r) (t : Torus s) (w : Torus r)
    (a b x : Extension G χ) :
    Gowers.delta a (Gowers.delta b (Sharp.Flat.proj i j
      (Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0 (t+j.torus ((6:ℕ) • w))))) x =
    Gowers.delta a (Gowers.delta b
      (Last.wave (p.track (i.comp j)) (p.offset i j t) w)) x :=
  (turn_second (G := G) (χ := χ) (Last.wave (p.track (i.comp j)) (p.offset i j t) w)
    (Sharp.Flat.proj i j (Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0
      (t+j.torus ((6:ℕ) • w)))) (i.iz (correction j t w)) (h.wave_lift j t w) a b x).symm

theorem wave_square (j : Primitive s r) (t : Torus s) (w : Torus r) :
    Sharp.Flat.square (Sharp.Flat.proj i j
      (Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0 (t+j.torus ((6:ℕ) • w)))) =
    Sharp.Flat.square (Last.wave (p.track (i.comp j)) (p.offset i j t) w) := by
  unfold Sharp.Flat.square
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => h.wave_second j t w q.1 q.2 x)

theorem wave_lower (j : Primitive s r) (t : Torus s) {δ : ℝ}
    (he : δ ≤ (∫ w, Sharp.Flat.square (Sharp.Flat.proj i j
      (Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0
        (t+j.torus ((6:ℕ) • w)))) ∂haar r).re) :
    δ ≤ (∫ w, Sharp.Flat.square (Last.wave (p.track (i.comp j)) (p.offset i j t) w)
      ∂haar r).re := by
  simpa only [h.wave_square j t] using he

end Flat
#print axioms turn_second
#print axioms Flat.wave_second
#print axioms Flat.wave_square
#print axioms Flat.wave_lower
end Cyclic.Sharp.Vertical.Packet
end
