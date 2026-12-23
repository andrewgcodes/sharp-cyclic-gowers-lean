import OrdersPartnersFourth

noncomputable section
namespace Cyclic.Orders.Nil
open Finset Sharp MeasureTheory UnitAddTorus Filter
open scoped Classical BigOperators ComplexConjugate Matrix
set_option autoImplicit false

variable {s : ℕ} {M : Twist.IMat s} {B : Vec s → Vec s → ℝ}
variable {θ : Z s → ℂ} {g h : Vec s → ℂ}

namespace Cross
open Gowers (delta)

def faces (g h : Vec s → ℂ) : Twist.Family s := fun w => if 0 ∈ w then g else h

def pair (g h : Vec s → ℂ) (w x : Vec s) : ℂ := h x * conj (g (x+w))

lemma cube_faces (g h : Vec s → ℂ) (w a b x : Vec s) :
    Gowers.cube (faces g h) ![w,a,b] x = delta b (delta a (pair g h w)) x := by
  have he : ![w,a,b] = Fin.cons w ![a,b] := by funext i; fin_cases i <;> rfl
  have ht (v : Word 2) : Gowers.vertex ![a,b] (x+w) v = Gowers.vertex ![a,b] x v + w := by
    unfold Gowers.vertex
    abel
  rw [he,← cube_two,Gowers.cube,Gowers.prod_vertices_succ]
  simp only [faces,Gowers.zero_notMem_succ,mem_insert_self,if_false,if_true,
    Gowers.vertex_cons,Gowers.vertex_cons_insert,ht,card_insert_of_notMem (Gowers.zero_notMem_succ _),
    card_map,Gowers.twist_succ,Gowers.cube,pair,Gowers.twist_mul,Gowers.twist_conj,prod_mul_distrib]

variable (hg : Twist.Conditions M B θ g) (hh : Twist.Conditions M B θ h)
include hg hh

lemma eval (w : Torus s) (x : Vec s) :
    cross B g h w (Ext.torus x) =
      Gowers.e (-B (Ext.rep w) x) * g (x + Ext.rep w) * conj (h x) := by
  have hp := hg.periodic_pair hh.shift (hg.preserves (Ext.rep w) 0)
  have he := hp.drop x
  simp only [Twist.action,Twist.dot_zero,add_zero] at he
  rw [cross,mul_comm,he,mul_comm]

lemma difference (w a : Torus s) (x : Vec s) :
    conj (cross B g h w (Ext.torus x)) * cross B g h w (Ext.torus x + a) =
    Gowers.e (-B (Ext.rep w) (Ext.rep a)) * delta (Ext.rep a) (pair g h (Ext.rep w)) x := by
  have he : Ext.torus x + a = Ext.torus (x + Ext.rep a) := by simp [Ext.torus_add]
  rw [he,eval hg hh,eval hg hh]
  simp only [hg.add_right,neg_add,Twist.phase_add,pair,delta,map_mul,Complex.conj_conj]
  have hc := Twist.unit_cancel (Twist.phase_norm (-B (Ext.rep w) x))
  linear_combination Gowers.e (-B (Ext.rep w) (Ext.rep a)) * h x * conj (g (x+Ext.rep w)) *
    conj (h (x+Ext.rep a)) * g (x+Ext.rep a+Ext.rep w) * hc

theorem cube_cross (w a b x : Torus s) :
    Gowers.cube (faces g h) ![Ext.rep w,Ext.rep a,Ext.rep b] (Ext.rep x) =
      conj (delta b (delta a (cross B g h w)) x) := by
  have h1 := difference hg hh w a (Ext.rep x)
  have h2 := difference hg hh w a (Ext.rep x + Ext.rep b)
  rw [Ext.torus_rep] at h1
  rw [Ext.torus_add,Ext.torus_rep,Ext.torus_rep] at h2
  rw [cube_faces,delta]
  conv_rhs => rw [delta,map_mul,Complex.conj_conj,delta,map_mul,Complex.conj_conj,h1]
  have he := congrArg (starRingEnd ℂ) h2
  rw [map_mul,Complex.conj_conj,map_mul] at he
  conv_rhs => rhs; rw [delta,he]
  let D := delta (Ext.rep a) (pair g h (Ext.rep w))
  linear_combination -D (Ext.rep x) * conj (D (Ext.rep x + Ext.rep b)) *
    Twist.unit_cancel (Twist.phase_norm (-B (Ext.rep w) (Ext.rep a)))

theorem mixed_integral (hu : ∀ x, ‖g x‖ ≤ 1) (hv : ∀ x, ‖h x‖ ≤ 1) :
    Twist.mixedMean (faces g h) =
      ↑(∫ w, ∑' k, ‖mFourierCoeff (cross B g h w) k‖^4 ∂haar s) := by
  rw [Twist.mixedMean,← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hm := (cross_measurable hg hh).of_uncurry_left (x := w)
  have he := torus_two_iterated hm (cross_bound B hu hv w)
  rw [torus_fourth hm (cross_bound B hu hv w)] at he
  simp only [cube_cross hg hh,integral_conj,← he,Complex.conj_ofReal]

#print axioms cube_faces
#print axioms cube_cross
#print axioms mixed_integral
end Cross

end Cyclic.Orders.Nil
end
