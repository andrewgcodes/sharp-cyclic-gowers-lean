import SharpDenomRank

/-! One threshold works for the iterated differences and for the images
arising from every possible pair of selected frequency subsets. -/

noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical Pointwise Matrix
set_option autoImplicit false

variable {p d : ℕ}

namespace Denom

theorem honest_above {S : Finset (Z d)} (h : height S < p) : honest p S := by
  intro k hk he
  funext i
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (k i) p).mp (congrFun he i)
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
    (by rw [Int.natAbs_natCast]; exact (le_height hk i).trans_lt h)

def clearHeight (S : Finset (Z d)) : ℕ :=
  let D := diff S
  let E := diff D
  let F := diff E
  let G := diff F
  max (height D) (max (height E) (max (height F) (max (height G) (height (diff G)))))

theorem clear_above {S : Finset (Z d)} (h : clearHeight S < p) : clear p S := by
  simp only [clearHeight,max_lt_iff] at h
  exact ⟨honest_above h.1,honest_above h.2.1,honest_above h.2.2.1,
    honest_above h.2.2.2.1,honest_above h.2.2.2.2⟩

def cutHeight (S : Finset (Z d)) : ℕ :=
  (diff (diff S)).powerset.sup fun X =>
    (diff S).powerset.sup fun Y => height ((diff (diff S)).image (combined X Y))

theorem cut_above {S X Y : Finset (Z d)} (h : cutHeight S < p)
    (hx : X ⊆ diff (diff S)) (hy : Y ⊆ diff S) :
    honest p ((diff (diff S)).image (combined X Y)) := by
  apply honest_above
  apply lt_of_le_of_lt _ h
  unfold cutHeight
  exact (Finset.le_sup (f := fun Y => height ((diff (diff S)).image (combined X Y)))
    (mem_powerset.mpr hy)).trans (Finset.le_sup (f := fun X =>
      (diff S).powerset.sup fun Y => height ((diff (diff S)).image (combined X Y)))
      (mem_powerset.mpr hx))

#print axioms clear_above
#print axioms cut_above
end Denom
end Cyclic.Sharp
end
