import SharpDenomSparseCorrection
import Mathlib.Tactic.FieldSimp

/-! The coordinate embedding. Both the dilated and undilated laws are
recorded. The latter detects exactly the horizontal congruences modulo q. -/

noncomputable section
namespace Cyclic.Sharp.Sparse
open Finset
open scoped Classical Matrix
set_option autoImplicit false

variable {ι κ R : Type} {r : ℕ}
variable {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}


theorem Point.eq_of_fields {u v : Point κ t R} (hx : u.x = v.x) (hs : u.s = v.s)
    (ht : u.tcoord = v.tcoord) (hv : u.v = v.v) : u = v := by
  cases u
  cases v
  simp_all

namespace Data
variable (M : Data C t) [Fintype κ] [Field R] [CharZero R]

theorem central_add (x y : κ → R) (v w : ι → R) (i : ι) :
    M.central (x+y) (fun k => v k + w k + bil (M.D k) x y) i =
      M.central x v i + M.central y w i + ∑ h, M.tcoord x i h * M.s y i h := by
  have he : (M.E i)ᵀ = M.E i := M.symm i
  simp only [central,correction_add he]
  simp only [E,bil_sub,bil_cross,tcoord,s]
  ring

theorem embed_mul (x y : κ → R) (v w : ι → R) :
    M.embed (x+y) (fun i => v i + w i + bil (M.D i) x y) =
      target (M.embed x v) (M.embed y w) := by
  apply Point.eq_of_fields
  · rfl
  · exact funext fun i => funext fun h => lin_add (M.b i h) x y
  · exact funext fun i => funext fun h => lin_add (M.a i h) x y
  · exact funext (M.central_add x y v w)

omit [CharZero R] in
theorem embed_inj {x y : κ → R} {v w : ι → R}
    (h : M.embed x v = M.embed y w) : x = y ∧ v = w := by
  have hx : x = y := congrArg Point.x h
  subst y
  refine ⟨rfl,funext fun i => ?_⟩
  exact add_right_cancel (show v i + correction (M.E i) x =
    w i + correction (M.E i) x from congrArg (fun z => z.v i) h)

theorem embed_lattice (x : κ → R) (v : ι → R) :
    Lattice (M.embed x v) ↔ (∀ j, Whole (x j)) ∧ (∀ i, Whole (v i)) := by
  constructor
  · rintro ⟨hx,_,_,hv⟩
    refine ⟨hx,fun i => ?_⟩
    have hq : Whole (correction (M.E i) x) :=
      correction_integral (E := M.E i) (M.symm i) hx
    have hh : Whole (v i + correction (M.E i) x) := hv i
    simpa only [add_sub_cancel_right] using hh.sub hq
  · rintro ⟨hx,hv⟩
    exact ⟨hx,fun i h => lin_integral (M.b i h) hx,fun i h => lin_integral (M.a i h) hx,
      fun i => (hv i).add (correction_integral (E := M.E i) (M.symm i) hx)⟩

theorem bil_scaled (x y : κ → R) (i : ι) :
    bil (M.D i) x y = rationalBil (C i) (fun j => (M.q:R)*x j) (fun k => (M.q:R)*y k) := by
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have h := congrArg (fun u : ℚ => (u:R)) (M.D_eq i j k)
  simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] at h
  rw [h]
  ring

theorem bil_cover (x y : κ → R) (i : ι) :
    bil (M.D i) (fun j => x j / M.q) (fun j => y j / M.q) = rationalBil (C i) x y := by
  have hp : (M.q:R) ≠ 0 := Nat.cast_ne_zero.mpr M.q_pos.ne'
  rw [M.bil_scaled]
  simp only [mul_div_cancel₀ _ hp]

theorem cover_mul (x y : κ → R) (v w : ι → R) :
    M.cover (x+y) (fun i => v i + w i + rationalBil (C i) x y) =
      target (M.cover x v) (M.cover y w) := by
  unfold cover
  rw [← M.embed_mul]
  simp only [M.bil_cover,Pi.add_apply,add_div]
  rfl

theorem cover_inj {x y : κ → R} {v w : ι → R} (h : M.cover x v = M.cover y w) :
    x = y ∧ v = w := by
  have hp : (M.q:R) ≠ 0 := Nat.cast_ne_zero.mpr M.q_pos.ne'
  obtain ⟨hxy,hvw⟩ := M.embed_inj h
  exact ⟨funext (fun i => (div_left_inj' hp).mp (congrFun hxy i)),hvw⟩

theorem cover_lattice (x : κ → R) (v : ι → R) :
    Lattice (M.cover x v) ↔ (∀ j, ∃ a : ℤ, x j = (M.q:R) * a) ∧
      (∀ i, Whole (v i)) := by
  have hp : (M.q:R) ≠ 0 := Nat.cast_ne_zero.mpr M.q_pos.ne'
  rw [cover,embed_lattice]
  constructor
  · rintro ⟨hx,hv⟩
    refine ⟨fun j => ?_,hv⟩
    obtain ⟨a,ha⟩ := hx j
    exact ⟨a,by rw [mul_comm]; exact (div_eq_iff hp).mp ha⟩
  · rintro ⟨hx,hv⟩
    refine ⟨fun j => ?_,hv⟩
    obtain ⟨a,ha⟩ := hx j
    exact ⟨a,(div_eq_iff hp).mpr (ha.trans (mul_comm _ _))⟩

theorem cover_integer_iff (x : κ → ℤ) (v : ι → ℤ) :
    Lattice (M.cover (fun j => (x j:R)) (fun i => (v i:R))) ↔ ∀ j, (M.q:ℤ) ∣ x j := by
  rw [cover_lattice]
  constructor
  · intro h j
    obtain ⟨a,ha⟩ := h.1 j
    exact ⟨a,by exact_mod_cast ha⟩
  · intro h
    refine ⟨fun j => ?_,fun i => ⟨v i,rfl⟩⟩
    obtain ⟨a,ha⟩ := h j
    exact ⟨a,by exact_mod_cast ha⟩

end Data
#print axioms Data.embed_mul
#print axioms Data.embed_lattice
#print axioms Data.cover_mul
#print axioms Data.cover_inj
#print axioms Data.cover_integer_iff

end Cyclic.Sharp.Sparse
end
