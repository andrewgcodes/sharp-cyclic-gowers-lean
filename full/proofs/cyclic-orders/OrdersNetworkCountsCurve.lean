import OrdersNetworkCountsTests
import OrdersCoordLead

/-! Lines of cubes on the cover and leading differences of their
characters. The offset disappears after the leading difference. -/

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sampling MeasureTheory Finset
open Sharp.Vertical (pairing)
open Sharp (Z)
open scoped Classical
set_option autoImplicit false
variable {d k p arity : ℕ} {G : Model d}

namespace Lines

variable (g : Cycle G p)

def raw (a v : Param arity ℤ) (n : ℤ) : Vec (dim G arity) :=
  encode G arity (fun w => g.path (atWord (line a v n) w))

lemma raw_curve (a v : Param arity ℤ) : (cubeModel G arity).Curve (raw g a v) := by
  apply all_keys
  intro i s
  change curveGrading.deg (wt G arity (key G arity i s)) (fun n => raw g a v n (key G arity i s))
  simp only [raw,encode_key,wt_key,atWord_line]
  refine coeff_deg s.val (f := fun n w => g.path (atWord a w+n*atWord v w) i) ?_
  intro w
  obtain ⟨q,hq,he⟩ := g.curve i
  simp_rw [he]
  exact curveGrading.eval (linear_deg (atWord a w) (atWord v w)) q hq

lemma vertices_cube (b : Param arity ℤ) : G.Cube (fun w => g.path (atWord b w)) := by
  rw [G.cube_iff]
  intro i
  obtain ⟨q,hq,he⟩ := g.curve i
  simp_rw [he]
  exact (Coord.BoolPoly.grading arity).eval (Coord.BoolPoly.affine_poly b.1 b.2) q hq

lemma decode_raw (a v : Param arity ℤ) (n : ℤ) (w : Vertex arity) :
    decode G arity (raw g a v n) w = g.path (atWord (line a v n) w) :=
  congrFun (decode_encode G arity (vertices_cube g (line a v n))) w

lemma raw_periodic (a v : Param arity ℤ) (x y : ℤ) (e : (x:ZMod p) = (y:ZMod p)) :
    (cubeModel G arity).EquivMod (raw g a v x) (raw g a v y) := by
  rw [Sampling.equiv_iff]
  intro w
  rw [decode_raw,decode_raw,atWord_line,atWord_line]
  exact g.periodic _ _ (by rw [Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul,e])

lemma decode_lead (f : ℤ → Vec (dim G arity)) (k : ℕ)
    (w : Vertex arity) :
    decode G arity (lead k f) w = lead k (fun n => decode G arity (f n) w) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have he (x y : Vec (dim G arity)) : decode G arity (x - y) w =
        decode G arity x w - decode G arity y w := by
      funext i
      simp only [decode,Pi.sub_apply,sub_mul,sum_sub_distrib]
    rw [lead,lead,ih]
    simp only [he]

lemma raw_lead (a v : Param arity ℤ) (w : Vertex arity) (i : Fin d) (hi : G.w i = k) :
    decode G arity (lead k (raw g a v)) w i = lead k g.path i * (real v ^ k) w := by
  rw [decode_lead]
  simp only [decode_raw,atWord_line,lead_affine g.curve _ _ k i hi,Pi.pow_apply,real]
  rw [mul_comm]

theorem raw_value (L : Test (cubeModel G arity)) (a v : Param arity ℤ) (hv : label L v ≠ 0) :
    L.value (raw g a v) = (contract L v hv).value g.path := by
  change pairing L.l (lead L.k (raw g a v)) = ∑ i, (label L v i:ℝ) * lead L.k g.path i
  rw [component_decode]
  refine sum_congr rfl fun i _ => ?_
  rw [label_real]
  by_cases hi : G.w i = L.k
  · have he : (fun w => decode G arity (lead L.k (raw g a v)) w i) =
        lead L.k g.path i • (real v ^ L.k) := funext fun w => raw_lead g a v w i hi
    rw [he,map_smul,smul_eq_mul,mul_comm]
  · rw [component_weight L hi,component_weight L hi,zero_mul]

lemma test_eq {a b : ℤ → Vec d} (L : Test G)
    (h : ∀ k i, G.w i = k → lead k a i = lead k b i) : L.value a = L.value b := by
  change (∑ i, (L.l i:ℝ) * lead L.k a i) = ∑ i, (L.l i:ℝ) * lead L.k b i
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : G.w i = L.k
  · rw [h L.k i hi]
  · rw [L.support i hi,Int.cast_zero,zero_mul,zero_mul]

#print axioms raw_curve
#print axioms raw_periodic
#print axioms raw_value
end Lines
end Cyclic.Orders.Nil.Balance
end
