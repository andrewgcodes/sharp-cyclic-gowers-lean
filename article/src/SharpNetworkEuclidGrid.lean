import SharpNetworkEuclidCount
import SharpNetwork

/-! Exact discretization. The normalizing factor two allows the Riemann
sums to approach one from either side. The fourth integer point is forced,
and a missing point contributes zero by the support hypothesis. -/

noncomputable section
namespace Cyclic.Sharp.Euclid
open Finset Filter MeasureTheory
open scoped Classical Pointwise BigOperators Topology
set_option autoImplicit false
variable {d n R m : ℕ}

abbrev Index (d R m : ℕ) := ↥(tile d R m)

def pointWeight (p : E d → ℝ) (R m : ℕ) (i : Index d R m) :=
  p (mesh m i.val) / (2 * (m:ℝ)^d)

def quadWeight (p : E d → ℝ) (R m : ℕ) (i j k l : Index d R m) :=
  if l.val = j.val + k.val - i.val then
    dens p (mesh m i.val) (mesh m j.val) (mesh m k.val) / (2 * (m:ℝ)^d)^3
  else 0

variable {p : E d → ℝ}

lemma triple_nonneg {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    0 ≤ triple a b c e := by
  unfold triple
  exact le_min (le_min (by positivity) (by positivity)) (le_min (by positivity) (by positivity))

lemma triple_div (a b c e : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    triple a b c e / r^3 = triple (a/r) (b/r) (c/r) (e/r) := by
  simp only [triple,div_mul_div_comm,← pow_two,← pow_succ,min_div_div_right (pow_nonneg hr 3)]

lemma fourth_mesh (i j k : Z d) :
    mesh m (j+k-i) = mesh m j + mesh m k - mesh m i := by
  funext s
  simp only [mesh,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add,sub_div,add_div]

lemma point_total (p : E d → ℝ) (R m : ℕ) :
    ∑ i, pointWeight p R m i = sum1 p R m / 2 := by
  unfold pointWeight sum1
  rw [← sum_div,div_div,mul_comm (2:ℝ)]
  congr 1
  exact sum_finset_coe (fun i => p (mesh m i)) _

lemma quad_sum_once (hp : ∀ x, 0 ≤ p x)
    (hzero : ∀ i : Z d, i ∉ tile d R m → p (mesh m i) = 0) (i j k : Index d R m) :
    ∑ l, quadWeight p R m i j k l =
      dens p (mesh m i.val) (mesh m j.val) (mesh m k.val) / (2 * (m:ℝ)^d)^3 := by
  by_cases hh : j.val+k.val-i.val ∈ tile d R m
  · let l : Index d R m := ⟨_,hh⟩
    rw [sum_eq_single_of_mem l (mem_univ l)]
    · exact if_pos rfl
    · intro a _ h
      exact if_neg (fun he => h (Subtype.ext he))
  · have he : dens p (mesh m i.val) (mesh m j.val) (mesh m k.val) = 0 := by
      apply le_antisymm _ (triple_nonneg (hp _) (hp _) (hp _) (hp _))
      unfold triple
      rw [← fourth_mesh,hzero _ hh]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans_eq (mul_zero _))
    simp [quadWeight,he]

theorem quad_total (hp : ∀ x, 0 ≤ p x)
    (hzero : ∀ i : Z d, i ∉ tile d R m → p (mesh m i) = 0) :
    ∑ i, ∑ j, ∑ k, ∑ l, quadWeight p R m i j k l = sum3 p R m / 8 := by
  simp only [quad_sum_once hp hzero,← sum_div]
  unfold sum3
  rw [div_div,mul_pow,show (2:ℝ)^3 = 8 by norm_num,mul_comm (8:ℝ)]
  congr 1
  let D := fun i j k : Z d => dens p (mesh m i) (mesh m j) (mesh m k)
  let S := tile d R m
  apply Eq.trans _ (sum_finset_coe (fun i => ∑ j ∈ S, ∑ k ∈ S, D i j k) S)
  apply sum_congr rfl
  intro i _
  apply Eq.trans _ (sum_finset_coe (fun j => ∑ k ∈ S, D i.val j k) S)
  apply sum_congr rfl
  intro j _
  exact sum_finset_coe (D i.val j.val) S

lemma point_nn (hp : ∀ x, 0 ≤ p x) (i : Index d R m) : 0 ≤ pointWeight p R m i :=
  div_nonneg (hp _) (by positivity)

lemma quad_nn (hp : ∀ x, 0 ≤ p x) (i j k l : Index d R m) : 0 ≤ quadWeight p R m i j k l := by
  unfold quadWeight
  split
  · exact div_nonneg (triple_nonneg (hp _) (hp _) (hp _) (hp _)) (by positivity)
  · exact le_rfl

lemma quad_relation (i j k l : Index d R m) (h : 0 < quadWeight p R m i j k l) :
    i.val - j.val - k.val + l.val = 0 := by
  unfold quadWeight at h
  split at h
  next e => rw [e]; abel
  next => exact (lt_irrefl _ h).elim

lemma quad_cap (hp : ∀ x, 0 ≤ p x) (i j k l : Index d R m) :
    quadWeight p R m i j k l ≤ triple (pointWeight p R m i) (pointWeight p R m j)
      (pointWeight p R m k) (pointWeight p R m l) := by
  unfold quadWeight
  split
  next he =>
    unfold dens pointWeight
    rw [he,fourth_mesh,triple_div _ _ _ _ (by positivity)]
  next => exact triple_nonneg (point_nn hp _) (point_nn hp _) (point_nn hp _) (point_nn hp _)

#print axioms quad_total
#print axioms quad_cap

end Cyclic.Sharp.Euclid
end
