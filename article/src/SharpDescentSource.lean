import SharpDescentDigits
import SharpShortStability

/-! Restrict the base and the four increments to a product event of
explicit Haar measure. Sums of at most five source clocks lie in tiles. -/
noncomputable section
namespace Cyclic.Sharp.Lower
open MeasureTheory Finset
open scoped Classical
open Cyclic.DescentSharp (write write_lt write_add digits limit)
set_option autoImplicit false

variable {r M : ℕ}

def seed (r M : ℕ) : Set (Torus (dim r)) :=
  ⋃ t : Pair r M, arc (8*M) (1/64) t

lemma seed_meas (r M : ℕ) : MeasurableSet (seed r M) :=
  MeasurableSet.iUnion (fun t => arc_meas _ _ t)

lemma seed_volume (r : ℕ) (hM : 0 < M) :
    (haar (dim r)).real (seed r M) = eps (8*r+6) := by
  have hd : Pairwise (Function.onFun Disjoint (fun t : Pair r M => arc (8*M) (1/64) t)) := by
    intro t u h
    exact Set.disjoint_left.mpr fun _ ht hu =>
      h (arc_unique (by positivity : 0 < 8*M) (by omega) (by norm_num : (1:ℝ)/64 ≤ 1) ht hu)
  rw [seed,measureReal_iUnion_fintype hd (fun t => arc_meas _ _ t)]
  simp only [arc_volume (by positivity : 0 < 8*M) (by omega : M ≤ 8*M)
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num : (1:ℝ)/64 ≤ 1),sum_const,card_univ,
    nsmul_eq_mul]
  have hcard : Fintype.card (Pair r M) = M^(r+r) := by
    simp [Pair,DescentSharp.Grid,DescentSharp.Word,pow_add]
  rw [hcard,limit,show 2*(8*M) = 2^4*M by ring,mul_pow,← pow_mul,
    show 4*(r+r) = 8*r by ring,eps,pow_add]
  push_cast
  have hp : (M:ℝ) ≠ 0 := by positivity
  field_simp
  ring

def source (r M : ℕ) : Set (CubeArgs 4 (dim r)) :=
  (Set.univ.pi (fun _ : Fin 4 => seed r M)) ×ˢ seed r M

lemma source_meas (r M : ℕ) : MeasurableSet (source r M) :=
  (MeasurableSet.univ_pi (fun _ : Fin 4 => seed_meas r M)).prod (seed_meas r M)

theorem source_volume (r : ℕ) (hM : 0 < M) :
    (cubeMeasure 4 (dim r)).real (source r M) = eps (5*(8*r+6)) := by
  rw [source,Measure.real_def,Measure.prod_prod,Measure.pi_pi,prod_const,card_univ,
    Fintype.card_fin,ENNReal.toReal_mul,ENNReal.toReal_pow,← Measure.real_def,seed_volume r hM]
  unfold eps
  rw [mul_comm 5,pow_mul,div_pow,one_pow]
  ring

theorem source_vertex (hM : 0 < M) {z : CubeArgs 4 (dim r)} (h : z ∈ source r M)
    (w : Finset (Fin 4)) :
    ∃ t : Pair r (8*M), Gowers.vertex z.1 z.2 w ∈ tile t := by
  have H (u : Finset (Fin 4)) :
      ∃ f : Fin (r+r) → ℕ, (∀ i, f i < (u.card+1)*M) ∧
        Gowers.vertex z.1 z.2 u ∈
        cell r (limit r (8*M)) (write (2*(8*M)) f) ((u.card+1:ℝ)/64) := by
    induction u using Finset.induction_on with
    | empty =>
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h.2
      refine ⟨digits t,?_,?_⟩
      · intro i; simpa using (show digits t i < M from Fin.isLt _)
      · simpa [arc] using ht
    | @insert j u hj ih =>
      obtain ⟨f,hf,hu⟩ := ih
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (h.1 j (Set.mem_univ _))
      rw [card_insert_of_notMem hj,Gowers.vertex_insert _ _ hj,
        show Gowers.vertex z.1 (z.2+z.1 j) u = Gowers.vertex z.1 z.2 u + z.1 j by
          unfold Gowers.vertex; abel]
      refine ⟨fun i => f i + digits t i,?_,?_⟩
      · intro i
        rw [Nat.add_mul,one_mul]
        exact Nat.add_lt_add (hf i) (Fin.isLt _)
      · have hn : u.card ≤ 4 := by simpa using card_le_univ u
        have hd (i : Fin (r+r)) : f i + digits t i < 2*(8*M) := by
          have hh := Nat.mul_le_mul_right M (show u.card + 1 ≤ 5 by omega)
          have hi : digits t i < M := Fin.isLt _
          have := hf i
          omega
        have hn' : (u.card:ℝ) ≤ 4 := by exact_mod_cast hn
        rw [← write_add,Nat.cast_succ,show ((u.card:ℝ)+1+1)/64 =
            ((u.card:ℝ)+1)/64 + 1/64 by ring]
        exact cell_add hu ht (by rw [write_add]; exact write_lt (by omega) hd) (by linarith)
  obtain ⟨f,hf,hu⟩ := H w
  have hn : w.card ≤ 4 := by simpa using card_le_univ w
  have hlt (i : Fin (r+r)) : f i < 8*M :=
    (hf i).trans_le (Nat.mul_le_mul_right M (by omega))
  obtain ⟨t,ht⟩ := realize_digits f hlt
  refine ⟨t,?_⟩
  rw [tile,arc,ht]
  have hn' : (w.card:ℝ) ≤ 4 := by exact_mod_cast hn
  exact ⟨hu.1,hu.2.trans (by linarith)⟩

#print axioms source_volume
#print axioms source_vertex

end Cyclic.Sharp.Lower
