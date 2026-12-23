import SharpNetworkCountsTests
import SharpCoordNormalize

/-! Lines of four-cubes on the cover and leading differences of their
characters. The offset disappears after the leading difference. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Coord.Sampling Vertical MeasureTheory Finset
open scoped Classical
set_option autoImplicit false
variable {d k p : ℕ} {G : Model d}

namespace Lines

variable (g : Cycle G p)

def raw (a v : Param ℤ) (n : ℤ) : Vec (dim G 4) :=
  encode G 4 (fun w => g.path (atWord (line a v n) w))

lemma raw_curve (a v : Param ℤ) : (cubeModel G 4).Curve (raw g a v) := by
  apply all_keys
  intro i s
  change curveGrading.deg (wt G 4 (key G 4 i s)) (fun n => raw g a v n (key G 4 i s))
  simp only [raw,encode_key,wt_key,atWord_line]
  refine coeff_deg s.val (f := fun n w => g.path (atWord a w+n*atWord v w) i) ?_
  intro w
  obtain ⟨q,hq,he⟩ := g.curve i
  simp_rw [he]
  exact curveGrading.eval (linear_deg (atWord a w) (atWord v w)) q hq

lemma vertices_cube (b : Param ℤ) : G.Cube (fun w => g.path (atWord b w)) := by
  rw [G.cube_iff]
  intro i
  obtain ⟨q,hq,he⟩ := g.curve i
  simp_rw [he]
  exact (BoolPoly.grading 4).eval (BoolPoly.affine_poly b.1 b.2) q hq

lemma decode_raw (a v : Param ℤ) (n : ℤ) (w : Word) :
    decode G 4 (raw g a v n) w = g.path (atWord (line a v n) w) :=
  congrFun (decode_encode G 4 (vertices_cube g (line a v n))) w

lemma raw_periodic (a v : Param ℤ) (x y : ℤ) (e : (x:ZMod p) = (y:ZMod p)) :
    (cubeModel G 4).EquivMod (raw g a v x) (raw g a v y) := by
  rw [Sampling.equiv_iff]
  intro w
  rw [decode_raw,decode_raw,atWord_line,atWord_line]
  exact g.periodic _ _ (by rw [Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul,e])

lemma decode_lead (f : ℤ → Vec (dim G 4)) (hk : 1 ≤ k) (hk' : k ≤ 3)
    (w : Word) (i : Fin d) :
    decode G 4 (lead k f) w i = lead k (fun n => decode G 4 (f n) w) i := by
  interval_cases k <;>
    simp only [lead,decode,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]

lemma raw_lead (a v : Param ℤ) (w : Word) (i : Fin d) (hi : G.w i = k) :
    decode G 4 (lead k (raw g a v)) w i = lead k g.path i * (real v ^ k) w := by
  rw [decode_lead _ ((G.positive i).trans_eq hi) (hi.symm.trans_le (G.degree i))]
  simp only [decode_raw,atWord_line,lead_affine g.curve _ _ k i hi,Pi.pow_apply,real]
  rw [mul_comm]

theorem raw_value (L : Test (cubeModel G 4)) (a v : Param ℤ) (hv : label L v ≠ 0) :
    L.value (raw g a v) = (contract L v hv).value g.path := by
  change pairing L.l (lead L.k (raw g a v)) = ∑ i, (label L v i:ℝ) * lead L.k g.path i
  rw [component_decode]
  refine sum_congr rfl fun i _ => ?_
  rw [label_real]
  by_cases hi : G.w i = L.k
  · have he : (fun w => decode G 4 (lead L.k (raw g a v)) w i) =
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
end Cyclic.Sharp.Balance
end
