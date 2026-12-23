import U3LinkArc
import U3ShortCount
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! Integer lifts of a set in a small arc for every chosen character. -/
noncomputable section
namespace Cyclic.U3.Lifts
open Finset U3Network
open scoped Classical Pointwise
set_option autoImplicit false
variable {p : ℕ} [NeZero p] {Ω : Finset (Plane p)}

abbrev Idx (Ω : Finset (Plane p)) := Bool ⊕ ↥Ω
abbrev V (Ω : Finset (Plane p)) := Idx Ω → ℤ

def base (z : V Ω) : Plane p := (z (.inl false),z (.inl true))

omit [NeZero p] in
lemma base_sub (x y : V Ω) : base (x-y) = base x - base y := by
  ext <;> simp [base]

def valid (Ω : Finset (Plane p)) : Submodule ℤ (V Ω) where
  carrier := {z | ∀ θ : ↥Ω, ((z (.inr θ) : ℤ) : ZMod p) = dot θ.val (base z)}
  zero_mem' := by intro θ; simp [dot,base]
  add_mem' := by
    intro x y hx hy θ
    rw [Pi.add_apply,Int.cast_add,hx θ,hy θ]
    simp only [base,dot,Pi.add_apply,Int.cast_add]
    ring
  smul_mem' := by
    intro m x hx θ
    rw [Pi.smul_apply,smul_eq_mul,Int.cast_mul,hx θ]
    simp only [base,dot,Pi.smul_apply,smul_eq_mul,Int.cast_mul]
    ring

def lift (Ω : Finset (Plane p)) (o x : Plane p) : V Ω
  | .inl false => x.1.val
  | .inl true => x.2.val
  | .inr θ => (dot θ.val (x-o)).valMinAbs

@[simp] lemma base_lift (o x : Plane p) : base (lift Ω o x) = x := by
  simp [base,lift]

lemma lift_sub_valid (o x y : Plane p) : lift Ω o x - lift Ω o y ∈ valid Ω := by
  intro θ
  rw [base_sub,base_lift,base_lift,Pi.sub_apply,Int.cast_sub]
  simp only [lift,ZMod.coe_valMinAbs,dot_sub]
  abel

lemma lift_injective (Ω : Finset (Plane p)) (o : Plane p) :
    Function.Injective (lift Ω o) :=
  Function.LeftInverse.injective (g := base) (base_lift o)

lemma lift_short {S : Finset (Plane p)} (o : Plane p) (ho : o ∈ S)
    (hcell : ∀ x ∈ S, ∀ y ∈ S, |(x.1.val:ℝ)-y.1.val| ≤ p/32 ∧ |(x.2.val:ℝ)-y.2.val| ≤ p/32)
    (hΩ : ∀ θ ∈ Ω, ∀ x ∈ S, ∀ y ∈ S, ‖chi θ (x-y)-1‖ ≤ 1/32)
    (x : Plane p) (hx : x ∈ S) (y : Plane p) (hy : y ∈ S) (i : Idx Ω) :
    |(lift Ω o x i:ℝ) - lift Ω o y i| ≤ p/32 := by
  rcases i with (j|θ)
  · cases j
    · simpa only [lift,Int.cast_natCast] using (hcell x hx y hy).1
    · simpa only [lift,Int.cast_natCast] using (hcell x hx y hy).2
  · simp only [lift]
    apply (abs_sub _ _).trans
    linarith only [lift_bound (hΩ _ θ.property x hx o ho),
      lift_bound (hΩ _ θ.property y hy o ho), Nat.cast_nonneg (α := ℝ) p]

lemma valid_inj {x y : V Ω} (hx : x ∈ valid Ω) (hy : y ∈ valid Ω)
    (sx : ∀ i, |(x i:ℝ)| ≤ p/32) (sy : ∀ i, |(y i:ℝ)| ≤ p/32)
    (he : base x = base y) : x = y := by
  funext i
  have hm : (x i:ZMod p) = (y i:ZMod p) := by
    rcases i with (j|θ)
    · cases j
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
    · rw [show (x (.inr θ):ZMod p) = _ from hx θ,show (y (.inr θ):ZMod p) = _ from hy θ,he]
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (by rw [Int.cast_sub,hm,sub_self]))
  have hpos : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
  have h : |(x i:ℝ)-y i| < p := (abs_sub _ _).trans_lt (by linarith [sx i,sy i])
  exact_mod_cast h

lemma preserve {S : Finset (Plane p)} {o : Plane p}
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |(lift Ω o x i:ℝ) - lift Ω o y i| ≤ p/32)
    {x y z t : Plane p} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (ht : t ∈ S)
    (h : x+y=z+t) : lift Ω o x + lift Ω o y = lift Ω o z + lift Ω o t := by
  have e : x-z=t-y := by rw [sub_eq_sub_iff_add_eq_add,h,add_comm z t]
  have he := valid_inj (lift_sub_valid (Ω := Ω) o x z) (lift_sub_valid o t y)
    (by simpa only [Pi.sub_apply,Int.cast_sub] using hs _ hx _ hz)
    (by simpa only [Pi.sub_apply,Int.cast_sub] using hs _ ht _ hy)
    (by rw [base_sub,base_sub,base_lift,base_lift,base_lift,base_lift,e])
  rw [sub_eq_sub_iff_add_eq_add, add_comm (lift Ω o t)] at he
  exact he

#print axioms preserve
end Cyclic.U3.Lifts
