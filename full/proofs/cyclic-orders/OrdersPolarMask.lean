import OrdersFractionSubstitute
import OrdersBracketFlagPhase

/-! Preserve the indicator at every vertex of every
translated diagonal cube, before averaging the auxiliary
variables of the fourth moment. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}


def masked (E : X p r → Prop) (g : X p r → ℂ) (x : X p r) : ℂ :=
  if E x then g x else 0

def active (E : X p r → Prop) (a : X p r) (b : Fin (copiesDiag r) → ZMod p)
    (c : ZMod p) (h : X p r) :=
  ∀ (w : Word r) j, E (fun i => a i + vertex (fun k => c*h k) (b j) w)

lemma mask_cube (E : X p r → Prop) (g : X p r → ℂ) (a h : X p r)
    (b : Fin (copiesDiag r) → ZMod p) (c y : ZMod p) :
    cube (fun _ => translates (line a (masked E g)) b) (fun i => c*h i) y =
      if active E a (fun j => y+b j) c h then
        cube (fun _ => translates (line a g) b) (fun i => c*h i) y else 0 := by
  have hv (w : Word r) (j : Fin (copiesDiag r)) :
      vertex (fun k => c*h k) y w + b j = vertex (fun k => c*h k) (y+b j) w :=
    add_right_comm _ _ _
  split
  · rename_i ha
    refine prod_congr rfl fun w _ => congrArg (twist w.card) ?_
    refine prod_congr rfl fun j _ => ?_
    rw [hv,line,line,masked,if_pos (ha w j)]
  rename_i ha
  unfold active at ha
  push Not at ha
  obtain ⟨w,j,hj⟩ := ha
  refine prod_eq_zero (mem_univ w) ?_
  have he : translates (line a (masked E g)) b (vertex (fun k => c*h k) y w) = 0 := by
    refine prod_eq_zero (mem_univ j) ?_
    rw [hv,line,masked,if_neg hj]
  simp only [he,twist_zero]

lemma mask_phase (E : X p r → Prop) (V : X p r → Vec m →ₗ[ℝ] ℝ) (u : Vec m)
    (a h : X p r) (b : Fin (copiesDiag r) → ZMod p) (c y : ZMod p) :
    cube (fun _ => translates (line a (masked E (fun h => e (-V h u)))) b) (fun i => c*h i) y =
      masked (active E a (fun j => y+b j) c)
        (fun h => e (-(phase V a (fun j => y+b j) c h u))) h := by
  rw [mask_cube,phase_cube,masked]

#print axioms mask_cube
#print axioms mask_phase

end Cyclic.Orders.Joint.Polarize
end
