import SharpNetworkCountsSpan
import Mathlib.Algebra.Polynomial.Roots

/-! A line through two integral parameter points leaves a prescribed
finite collection of nonzero polynomial conditions true away from
finitely many integer parameters. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Coord.Sampling Vertical MeasureTheory Finset
open scoped Classical
set_option autoImplicit false
variable {d k p : ℕ} {G : Model d}

namespace Lines

def line (a b : Param ℤ) (n : ℤ) : Param ℤ := a + n • b

lemma atWord_line (a b : Param ℤ) (n : ℤ) (w : Word) :
    atWord (line a b n) w = atWord a w + n * atWord b w := by
  rw [line,atWord_add]
  simp only [atWord,affine,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.mul_sum]

lemma linear_deg (x y : ℤ) : curveGrading.deg 1 (fun n => ((x+n*y : ℤ) : ℝ)) := by
  exact ⟨Polynomial.C (x:ℝ) + Polynomial.X * Polynomial.C (y:ℝ),
    Polynomial.natDegree_add_le _ _ |>.trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp))),by simp⟩

lemma coeff_deg (s : Word) {f : ℤ → Word → ℝ}
    (h : ∀ w, curveGrading.deg k (fun n => f n w)) :
    curveGrading.deg k (fun n => Sampling.coeff s (f n)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    simp_rw [coeff_eq s]
    exact curveGrading.sub (h s) (curveGrading.sum
      (f := fun t : proper s => fun n => Sampling.coeff t.val (f n))
      (fun t _ => ih _ (proper_lt t.property)))

lemma finite_roots {F : ℤ → ℝ} (h : curveGrading.deg k F)
    (hn : ∃ n, F n ≠ 0) : {n | F n = 0}.Finite := by
  obtain ⟨Q,_,hQ⟩ := h
  obtain ⟨m,hm⟩ := hn
  have h0 : Q ≠ 0 := by
    intro he
    apply hm
    rw [hQ,he,Polynomial.eval_zero]
  refine (Q.roots.toFinset.finite_toSet.preimage
    (Int.cast_injective (α := ℝ)).injOn).subset ?_
  intro n hn
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h0).mpr ((hQ n).symm.trans hn))

theorem simultaneous {ι : Type} (S : Finset ι) (F : ι → Param ℤ → ℝ)
    (h : ∀ i, ∃ v, F i v ≠ 0)
    (hp : ∀ i a b, ∃ k, curveGrading.deg k (fun n => F i (line a b n))) :
    ∃ v, ∀ i ∈ S, F i v ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := h i
    let bad := fun j => {n : ℤ | F j (line a (b-a) n) = 0}
    have hf (j) (hj : j ∈ insert i S) : (bad j).Finite := by
      obtain ⟨k,hk⟩ := hp j a (b-a)
      refine finite_roots hk ?_
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨1,by simpa [line] using hb⟩
      · exact ⟨0,by simpa [line] using ha j hj⟩
    obtain ⟨n,hn⟩ := ((insert i S).finite_toSet.biUnion hf).exists_notMem
    exact ⟨line a (b-a) n,fun j hj he => hn <| Set.mem_biUnion hj he⟩

#print axioms simultaneous
end Lines
end Cyclic.Sharp.Balance
end
