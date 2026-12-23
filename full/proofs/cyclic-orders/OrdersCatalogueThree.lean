import OrdersCatalogueWord

/-! The three-direction test uses the same full written word,
padding with two copies of its first edge of weight zero. -/
noncomputable section
namespace Cyclic.Orders.Joint.Catalogue
open Finset
open Cube (pr)
open Response (Pairs)
open Rectify (Admissible)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p B J : ℕ} {V : Type} [AddCommGroup V]

def triangle (x y z : Edge p B) : Frame p B := ![x,y,z,x,x]
def coeff₃ : Fin 5 → ℤ := ![1,1,-1,0,0]

theorem triangle_bound {a : ℕ} (ha : 1 ≤ a) (i : Fin 5) : (coeff₃ i).natAbs ≤ a := by
  fin_cases i <;> simp [coeff₃,ha]

variable {x y z : Edge p B}
theorem triangle_live {P : ZMod p → Prop} (hx : x.live P) (hy : y.live P) (hz : z.live P) :
    ∀ i, (triangle x y z i).live P := by
  intro i
  fin_cases i <;> first | exact hx | exact hy | exact hz

theorem triangle_value {f : ZMod p → V} {a b c : V}
    (hx : x.reads f a) (hy : y.reads f b) (hz : z.reads f c) :
    (Frame.word (triangle x y z) coeff₃).value f =
      Frame.scale (triangle x y z) • (a+b-c) := by
  rw [Frame.evaluate _ _ _ ![a,b,c,a,a] (by
    intro i;fin_cases i <;> first | exact hx | exact hy | exact hz)]
  simp [Fin.sum_univ_succ,coeff₃,sub_eq_add_neg,add_assoc]

theorem triangle_zero {f : ZMod p → V} {a b : V}
    (hx : x.reads f a) (hy : y.reads f b) (hz : z.reads f (a+b)) :
    (Frame.word (triangle x y z) coeff₃).value f = 0 := by
  rw [triangle_value hx hy hz,sub_self,smul_zero]

#print axioms triangle_zero
end Cyclic.Orders.Joint.Catalogue
end
