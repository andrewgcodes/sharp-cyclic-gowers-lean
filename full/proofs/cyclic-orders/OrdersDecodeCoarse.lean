import OrdersDriftBundle

/-! Restore periods after evaluating the two long integer
terms. Absorb the fractional part of the coarse correction
once into the bounded lift and once into the coarse scalar. -/
noncomputable section
namespace Cyclic.Orders.Joint.Decode
open Finset
open NearFour (Vec Lifts BiAffine)
open NearFour.Slope (Y read Gap)
open NearFour.Metric (Close)
open Drift (Space step real project)
open NearFour.ShortGrid (Coeff)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d p m n b c r s : ℕ} {U : Vec d} {W : Submodule ℝ (Vec d)} {R B : ℝ}

def part (g : Y d) (i : Fin d) := Int.fract (g.2 i)
def value (U : Vec d) (g : Y d) := g.1 - read U (part g)

lemma part_le (g : Y d) : ‖part g‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [part,Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

theorem restore (h : Gap U W R)
    {x : ℝ} {f g : Y d}
    (ha : Close (step U W) B (real U W x - (project U W f + project U W g))) :
    ∃ v : Vec d, ‖v‖ ≤ B+d*R+1 ∧ Coord.integral (v - -f.2) ∧
      x = f.1 + read U v + value U g := by
  change Close (step U W) B
    (project U W (x,0) - (project U W f + project U W g)) at ha
  rw [← map_add,← map_sub] at ha
  obtain ⟨e,he,hr,hi⟩ := ((Drift.close_iff _).mp ha).represent h
  refine ⟨e+part g,(norm_add_le ..).trans (add_le_add he (part_le g)),?_,?_⟩
  · have hu : Coord.integral (g.2-part g) := by
      intro i
      exact ⟨⌊g.2 i⌋,by rw [Pi.sub_apply,part,Int.fract,sub_sub_cancel]⟩
    have hh := hi.sub hu
    simp only [Prod.snd_sub,Prod.snd_add] at hh
    convert hh using 1
    abel
  change read U e = x - (f.1+g.1) at hr
  rw [value,map_add,hr]
  ring

#print axioms restore
end Cyclic.Orders.Joint.Decode
end
