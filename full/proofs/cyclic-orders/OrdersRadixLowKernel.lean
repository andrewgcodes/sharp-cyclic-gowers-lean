import OrdersRadixLowChart

/-! The low orbit retains both input clocks faithfully.
A sum of representatives can be replaced by their ordered product
inside the same right coset, including at a modular wrap. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Rebase (Low visit)
open NearFour.Sweep (Seed site)
open ArrayLift (Placement JointReadout placedCost placedRate selected)
variable {P p K A B T m n : ℕ}
variable {W : Low p → ZMod P → ℂ} {ι : Type} {v : ι → ZMod P} {u : ι → Low p}
variable {U L : ℕ} {z : Seed P} {x b b' : Low p} {w : ι → ZMod P} {ε : ℝ}
open Sharp (eps)
open Response (Point)
variable {a r j : ℕ} {width : Fin r → ℕ} {axis : Fin r → Fin 3}
  {q : (i : Fin r) → Low p → Fin (width i) → ℝ} {E : Point (ZMod p) → Prop}
  {M : Measurements p P width}
open Cube (pr)
variable {H : Fin r → Table p n} {D : Point (ZMod p) → Prop}
open ArrayLift (Sample Depth Filtered realWord filtered_word reduce_clocks)
open Rebase (digit digit_cast digit_real)
variable {k : ℕ} {S : ι → Low p → ZMod P → ℂ}
variable [NeZero P] [NeZero p]


def lowVisit (J : JointReadout k A L n S) (b : Low p) :=
  visit J.model J.first J.second J.third (0 : ZMod P) b

theorem low_add (J : JointReadout k A L n S) (b c : Low p) :
    J.model.EquivMod (lowVisit J (b+c)) (J.model.mul (lowVisit J b) (lowVisit J c)) := by
  have he := reduce_clocks J.clocks 0 (b+c)
    (l:=(0:ℤ)+0) (i:=((b 0).val:ℤ)+(c 0).val) (j:=((b 1).val:ℤ)+(c 1).val)
    (by simp) (by simp) (by simp)
  have hh := ArrayLift.realWord_add J.clocks 0 (b 0).val (b 1).val 0 (c 0).val (c 1).val
  have hn (s : Low p) :
      realWord J.model J.first J.second J.third 0 (s 0).val (s 1).val = lowVisit J s := by
    simpa only [lowVisit,visit,Rebase.word,Model.orbit,ZMod.val_zero,Nat.cast_zero] using
      ArrayLift.realWord_nat J.model J.first J.second J.third 0 (s 0).val (s 1).val
  simp only [Int.cast_natCast,Int.cast_zero,zero_add,hn] at hh
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_zero,zero_add,hh] at he
  exact he

theorem low_return (J : JointReadout k A L n S) (b : Low p) :
    Nil.integral (lowVisit J b) ↔ b = 0 := by
  have he := J.clocks.period 0 (b 0).val (b 1).val
  have hi : lowVisit J b = Rebase.word J.model J.first J.second J.third 0
      (b 0).val (b 1).val := by
    rw [lowVisit,visit,Model.orbit,ZMod.val_zero]
    rfl
  rw [hi,he]
  constructor
  · rintro ⟨_,h₀,h₁⟩
    have hz (s : ZMod p) (hs : p ∣ s.val) : s = 0 := by
      have hval : s.val = 0 := by
        by_contra hn
        exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) s.val_lt) hs
      rw [← ZMod.natCast_zmod_val s,hval,Nat.cast_zero]
    exact funext (Fin.forall_fin_two.mpr ⟨hz _ h₀,hz _ h₁⟩)
  rintro rfl
  simp

theorem low_coset (J : JointReadout k A L n S) (b c : Low p) :
    J.model.EquivMod (lowVisit J b) (lowVisit J c) ↔ b = c := by
  constructor
  · intro h
    have hm := low_add J b (c-b)
    rw [add_comm b,sub_add_cancel] at hm
    have hi := h.trans hm
    rw [Model.EquivMod,J.model.inv_mul_cancel,low_return] at hi
    exact (sub_eq_zero.mp hi).symm
  rintro rfl
  exact .refl _

theorem low_chart_coset (J : JointReadout k A L n S) (b c : Low p) :
    J.model.EquivMod (lowChart J (Rebase.low b)) (lowChart J (Rebase.low c)) ↔ b = c := by
  constructor
  · intro h
    exact (low_coset J b c).mp
      ((low_representative J b).trans (h.trans (low_representative J c).symm))
  rintro rfl
  exact .refl _

#print axioms low_add
#print axioms low_return
#print axioms low_coset
#print axioms low_chart_coset

end Cyclic.Orders.Joint.Radix
end
