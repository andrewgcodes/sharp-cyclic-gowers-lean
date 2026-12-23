import OrdersCoupledRound

/-! Lift the original value to a graph carrying two
auxiliary real coordinates. Discard the span of the short
paired relations only on the auxiliary coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}

section
def graph (π : Vec r →+ G) (u : Fin m → G) (p : ℕ) (H : ℝ) :
    AddSubgroup (G × (Vec m × Vec r)) where
  carrier := {a | ∃ (z : Z m) (y : Vec r), read u z + π y = a.1 ∧
    a.2 - (realZ z,y) ∈ space π u p H}
  zero_mem' := ⟨0,0,by simp,by simp;exact zero_mem _⟩
  add_mem' := by
    rintro a b ⟨z,y,hz,ha⟩ ⟨w,x,hw,hb⟩
    refine ⟨z+w,y+x,?_,?_⟩
    · rw [map_add,map_add,add_add_add_comm,hz,hw]
      rfl
    rw [Prod.snd_add,map_add,show (realZ z + realZ w,y+x) = (realZ z,y)+(realZ w,x) from rfl,add_sub_add_comm]
    exact (space π u p H).add_mem ha hb
  neg_mem' := by
    rintro a ⟨z,y,hz,ha⟩
    refine ⟨-z,-y,?_,?_⟩
    · rw [map_neg,map_neg,← neg_add,hz]
      rfl
    rw [Prod.snd_neg,map_neg,show (-realZ z,-y) = -(realZ z,y) from rfl,
      show -a.2 - -(realZ z,y) = -(a.2 - (realZ z,y)) by abel]
    exact (space π u p H).neg_mem ha

def cls (π : Vec r →+ G) (u : Fin m → G) (p : ℕ) (H : ℝ)
    (w : G → Vec m × Vec r) (x : G) :=
  QuotientAddGroup.mk' (graph π u p H) (x,w x)

variable {d : ℕ} {w : G → Vec m × Vec r} {x : G}

theorem kill {z : Z m} {y : Vec r}
    (he : d • x = read u z + π y) (hz : d • w x = (realZ z,y)) :
    d • cls π u p H w x = 0 := by
  rw [cls,← map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  refine ⟨z,y,he.symm,?_⟩
  change d • w x - (realZ z,y) ∈ _
  rw [hz,sub_self]
  exact zero_mem _

#print axioms kill
end

/-! Vanishing in the graph quotient gives an integral
readout with explicit coefficient and error bounds. The real
correction survives until the final identity. -/
section
theorem recover {d : ℕ} {w : G → Vec m × Vec r} {x : G} {L R : ℝ}
    (h : d • cls π u p H w x = 0) (hw : ‖(w x).1‖ ≤ L) (hy : ‖(w x).2‖ ≤ R)
    (hH : 0 ≤ H) :
    ∃ z : Z m, ‖realZ z‖ ≤ d*L + ((m:ℝ)+r)*p ∧
      Close π (d*R + ((m:ℝ)+r)*H) (d • x - read u z) := by
  rw [cls,← map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨z,y,hz,hs⟩ := h
  change read u z + π y = d • x at hz
  change d • w x - (realZ z,y) ∈ space π u p H at hs
  obtain ⟨a,b,he,ha,hb⟩ := round_pair hs hH
  change ‖d • (w x).1 - realZ z - realZ a‖ ≤ _ at ha
  change ‖d • (w x).2 - y - b‖ ≤ _ at hb
  refine ⟨z+a,?_,y+b,?_,?_⟩
  · rw [map_add,show realZ z+realZ a = d • (w x).1 - (d • (w x).1 - realZ z - realZ a) by abel]
    exact (norm_sub_le ..).trans (add_le_add ((norm_nsmul_le ..).trans
      (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))) ha)
  · rw [show y+b = d • (w x).2 - (d • (w x).2 - y - b) by abel]
    exact (norm_sub_le ..).trans (add_le_add ((norm_nsmul_le ..).trans
      (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))) hb)
  rw [map_add,map_add,eq_sub_iff_add_eq,add_add_add_comm,add_comm (π y),add_comm (π b),he,
    add_zero,hz]

#print axioms recover
end

end Cyclic.Orders.Joint.Coupled
end
