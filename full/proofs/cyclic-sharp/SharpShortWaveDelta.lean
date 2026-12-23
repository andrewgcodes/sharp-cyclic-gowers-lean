import SharpShortWaveCover

/-! Descent of second differences through a surjective homomorphism
when the two lifts differ by a phase with constant first differences. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory UnitAddTorus Coord
open scoped Classical Matrix ComplexConjugate ENNReal
set_option autoImplicit false
variable {d N s r : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}

lemma delta_descend {A E : Type} [AddCommGroup A] [AddCommGroup E]
    (L : A →+ E) (hl : Function.Surjective L) (F H : E → ℂ) (φ : A → ℂ)
    (hf : ∀ y, F (L y) = φ y * H (L y))
    (hφ : ∀ u, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ y, Gowers.delta u φ y = z)
    (a b x : E) :
    Gowers.delta a (Gowers.delta b F) x = Gowers.delta a (Gowers.delta b H) x := by
  obtain ⟨u,rfl⟩ := hl b
  obtain ⟨z,hz,hz'⟩ := hφ u
  have hd (v : E) : Gowers.delta (L u) F v = z * Gowers.delta (L u) H v := by
    obtain ⟨y,rfl⟩ := hl v
    rw [Gowers.delta,Gowers.delta,← map_add,hf,hf,map_mul,mul_mul_mul_comm]
    exact congrArg (· * (H (L y) * conj (H (L (y+u))))) (hz' y)
  change Gowers.delta (L u) F x * conj (Gowers.delta (L u) F (x+a)) =
    Gowers.delta (L u) H x * conj (Gowers.delta (L u) H (x+a))
  rw [hd,hd,map_mul,mul_mul_mul_comm,Lifted.unit_right hz,one_mul]

lemma turn_delta (G : Model d) (χ : Z (count G 3)) (n : Period G) (y x : Cover G) :
    Gowers.delta y (fun z => conj (turn G χ n z)) x =
      Gowers.e (pairing y.2 (C G (realZ n) (realZ n)) / 2) := by
  rw [Gowers.delta,Complex.conj_conj,turn_add,← mul_assoc,
    Twist.unit_cancel (turn_norm _ _ _ _),one_mul]

lemma turn_second (F H : Extension G χ → ℂ) (n : Period G)
    (he : ∀ y, F (Ext.lift (M G χ) y) = conj (turn G χ n y) * H (Ext.lift (M G χ) y))
    (a b x : Extension G χ) :
    Gowers.delta a (Gowers.delta b F) x = Gowers.delta a (Gowers.delta b H) x := by
  apply delta_descend (Ext.lift (M G χ)) (Ext.lift_surjective _) F H
    (fun y => conj (turn G χ n y)) he
  exact fun u => ⟨_,Twist.phase_norm _,turn_delta G χ n u⟩

#print axioms turn_second
end Cyclic.Sharp.Vertical.Packet
end
