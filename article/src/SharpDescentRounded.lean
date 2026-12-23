import SharpObstructionDefs
import SharpPartnersPhase
import GowersGrid

/-! Rounding affine times on a small centered window. Each parallelogram
error is an integer of absolute value strictly less than one. This works
at all vertices, without choosing special representatives on the faces. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Finset
open Vertical (realZ)
set_option autoImplicit false

variable {r n : ℕ}

lemma centered_equiv {x y : Vec (dim r)} (h : (model r).EquivMod x y) :
    centered (time r x) = centered (time r y) := by
  obtain ⟨a,ha,rfl⟩ := Model.equiv_iff.mp h
  obtain ⟨k,hk⟩ := Clock.integral_vec (Clock.time_integral_of_integral (r := r) ha)
  rw [Clock.sum_time,hk,centered_add]

lemma rounded_relation {x y z t : Vec r} (i : Fin r) (he : x i + y i = z i + t i)
    (hx : |centered x i| < 1/4) (hy : |centered y i| < 1/4)
    (hz : |centered z i| < 1/4) (ht : |centered t i| < 1/4) :
    rounded x i + rounded y i = rounded z i + rounded t i := by
  let a := rounded x i + rounded y i - (rounded z i + rounded t i)
  have h : |(a:ℝ)| < 1 := by
    simp only [a,Int.cast_sub,Int.cast_add,abs_lt]
    simp only [centered,realZ,Pi.sub_apply,abs_lt] at hx hy hz ht
    constructor <;> linarith
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast h : |a| < 1))

lemma affine_of_linear {g : Vertex n → ℝ} (h : BoolPoly 1 g) : Gowers.Affine g := by
  induction h with
  | term s hs c =>
    intro w i hi
    rcases (show s.card = 0 ∨ s.card = 1 by omega) with h₀|h₁
    · simp [card_eq_zero.mp h₀,mono]
    obtain ⟨j,rfl⟩ := card_eq_one.mp h₁
    by_cases he : j = i
    · subst j; simp [mono,hi]
    · simp [mono,he]
  | add _ _ ih ig =>
    intro w i hi
    dsimp only
    rw [add_add_add_comm,ih w i hi,ig w i hi,add_add_add_comm]

lemma rounded_affine {a : Vertex n → Vec r}
    (ha : ∀ i, BoolPoly 1 (fun w => a w i))
    (hc : ∀ w i, |centered (a w) i| < 1/4) :
    Gowers.Affine (fun w => rounded (a w)) := by
  intro w j hj
  funext i
  exact rounded_relation i (affine_of_linear (ha i) w j hj) (hc _ i) (hc _ i) (hc _ i) (hc _ i)

theorem argument_poly {a : Vertex n → Vec r}
    (ha : ∀ i, BoolPoly 1 (fun w => a w i))
    (hc : ∀ w i, |centered (a w) i| < 1/4) (i : Fin r) :
    BoolPoly 1 (fun w => (-realZ (rounded (a w))) i) := by
  let z := fun w => rounded (a w) i
  have hz : Gowers.Affine z := fun w j hj => congrFun (rounded_affine ha hc w j hj) i
  have hp : BoolPoly 1 (fun w => (z w:ℝ)) := by
    rw [← hz.recover]
    exact BoolPoly.affine_poly _ _
  simpa only [realZ,Pi.neg_apply,z,neg_one_mul] using hp.scale (-1)

#print axioms centered_equiv
#print axioms rounded_affine
#print axioms argument_poly

end Cyclic.Sharp.Obstruction
