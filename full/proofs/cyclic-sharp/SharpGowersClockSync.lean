import SharpGowersObstructionHaar
import SharpObstructionClockDefs

/-! A single clock condition at n=1 suffices. Its value may change
by an integer when the joining is reduced. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction.Joining
open Coord Balance Vertical MeasureTheory Finset
open Control.Period (H)
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {a d e r p : ℕ} {G : Model d} {K : Model a} {J : Model e}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p}
variable {F : Regular.Readout (model r)} {B : Regular.Readout (H J)} {ε : ℝ}
variable {π : G.Hom (model r)} {ψ : G.Hom (H J)}


def OnTick [NeZero p] (ψ : G.Hom (H J)) (g : Cycle G p) :=
  ∃ z : ℤ, tick J (ψ.toFun (g.path 1)) = 1 / (p:ℝ) + z

lemma tick_integer_shift {x y : Vec (Control.Period.dim J)} (h : (H J).EquivMod x y) :
    ∃ z : ℤ, tick J y = tick J x + z := by
  obtain ⟨b,hb,rfl⟩ := Model.equiv_iff.mp h
  obtain ⟨z,hz⟩ := hb (Control.Period.key J .T)
  refine ⟨z,?_⟩
  rw [tick,Control.Period.read_mul]
  exact congrArg (tick J x + ·) hz

lemma OnTick.down [NeZero p] {g : Cycle G p} (ht : OnTick ψ g) {ρ : K.Hom G}
    {g' : Cycle K p} (he : ∀ n, G.EquivMod (g.path n) (ρ.toFun (g'.path n))) :
    OnTick (compose ψ ρ) g' := by
  obtain ⟨m,hm⟩ := ht
  obtain ⟨z,hz⟩ := tick_integer_shift (ψ.equiv (he 1))
  refine ⟨m+z,?_⟩
  change tick J (ψ.toFun (ρ.toFun (g'.path 1))) = _
  rw [hz,hm,Int.cast_add,add_assoc]

lemma Represents.onTick [NeZero p] {g : Cycle G p} {j : Cycle (H J) p}
    (he : Represents ψ g j) (hj : Ticking J j) : OnTick ψ g := by
  obtain ⟨m,hm⟩ := hj
  obtain ⟨z,hz⟩ := tick_integer_shift (he 1).symm
  exact ⟨m+z,by rw [hz,hm,Int.cast_add,add_assoc]⟩

lemma ratio_nonintegral {c : ℤ} (hc : c ≠ 0) (p : ℕ) (hp : c.natAbs < p) :
    ¬∃ z : ℤ, (c:ℝ)/p = z := by
  rintro ⟨z,hz⟩
  have hpos : 0 < p := Nat.zero_le _ |>.trans_lt hp
  have he : (c:ℝ) = p * (z:ℝ) := by rw [mul_comm]; exact (div_eq_iff (by positivity)).mp hz
  have hd : (p:ℤ) ∣ c := ⟨z,by exact_mod_cast he⟩
  exact hc (Int.eq_zero_of_abs_lt_dvd hd (by rw [Int.abs_eq_natAbs]; exact Nat.cast_lt.mpr hp))

lemma free_nonintegral (hu : JointFree u) {l : Z (dim r)} {c : ℤ} (hne : l ≠ 0 ∨ c ≠ 0)
    (hl : ∀ i, (model r).w i ≠ 1 → l i = 0) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ¬∃ z : ℤ, pairing l ((u p).path 1) + (c:ℝ)/p = z := by
  by_cases he : l = 0
  · subst l
    refine ⟨c.natAbs+1,fun p _ _ hp => ?_⟩
    simpa [pairing] using ratio_nonintegral (hne.resolve_left (not_not.mpr rfl)) p hp
  · exact hu l ⟨he,hl⟩ c

lemma joint_impossible (hu : JointFree u) {l : Z (dim r)} {c : ℤ} (hne : l ≠ 0 ∨ c ≠ 0)
    (hl : ∀ i, (model r).w i ≠ 1 → l i = 0)
    (he : ∀ x, pairing l (π.toFun x) + (c:ℝ) * tick J (ψ.toFun x) = 0) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p,
      OnTick ψ g → ¬ Represents π g (u p) := by
  obtain ⟨P,hP⟩ := free_nonintegral hu hne hl
  refine ⟨P,?_⟩
  intro p _ hp hm g ht hs
  obtain ⟨m,ht⟩ := ht
  obtain ⟨b,hb,hx⟩ := Model.equiv_iff.mp (hs 1)
  obtain ⟨a,ha⟩ := pairing_whole l hb
  have hmul : pairing l ((model r).mul (π.toFun (g.path 1)) b) =
      pairing l (π.toFun (g.path 1)) + pairing l b := by
    by_cases hn : l = 0
    · simp [hn,pairing]
    exact horizontal_mul ⟨hn,hl⟩ _ _
  apply hP p hp hm
  refine ⟨a-c*m,?_⟩
  rw [← hx,hmul,ha,Int.cast_sub,Int.cast_mul]
  have hh := he (g.path 1)
  rw [ht] at hh
  linear_combination hh

#print axioms OnTick.down
#print axioms joint_impossible

end Cyclic.Sharp.Obstruction.Joining
end
