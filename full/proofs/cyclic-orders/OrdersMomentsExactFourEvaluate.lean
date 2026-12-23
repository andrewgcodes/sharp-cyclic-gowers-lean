import OrdersMomentsExactFourPacking

/-! Dual integer rows and their restrictions to the kernel fibre. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

variable {d p : ℕ} {X : Type}

def pair (x y : Z d) : ℤ := ∑ i, x i * y i
def test (v : X → Z d) : Z d →ₗ[ℤ] (X → ℤ) where
  toFun a x := pair a (v x)
  map_add' a b := by ext x; simp [pair,add_mul,sum_add_distrib]
  map_smul' c a := by ext x; simp [pair,mul_sum,mul_assoc]

def evalQ (v : X → Z d) : Q d →ₗ[ℚ] (X → ℚ) where
  toFun a x := ∑ i, a i * (v x i:ℚ)
  map_add' a b := by ext x; simp [add_mul,sum_add_distrib]
  map_smul' c a := by ext x; simp [mul_sum,mul_assoc]

lemma eval_cast (v : X → Z d) (a : Z d) :
    evalQ v (rat d a) = Extract.rational X (test v a) := by
  ext x
  change (∑ i, (a i:ℚ) * (v x i:ℚ)) = ((∑ i, a i * v x i : ℤ) : ℚ)
  push_cast
  rfl

lemma test_zero {v : X → Z d} {a : Z d} (h : rat d a ∈ (evalQ v).ker) (x : X) :
    pair a (v x) = 0 := by
  rw [LinearMap.mem_ker,eval_cast] at h
  exact Int.cast_injective (α := ℚ) (by rw [Int.cast_zero]; exact congrFun h x)

lemma span_coords {R : Type} [CommRing R] (v : Fin d → R) :
    ∑ i, v i • (Pi.single i (1:R) : Fin d → R) = v := by
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

lemma recover {v : X → Z d} {z : Z d}
    (h : ∀ a ∈ (evalQ v).ker, ∑ i, a i * (z i:ℚ) = 0) :
    rat d z ∈ Submodule.span ℚ (Set.range (fun x => rat d (v x))) := by
  by_contra he
  obtain ⟨f,hf,hs⟩ := Submodule.exists_le_ker_of_notMem he
  let a := fun i => f (Pi.single i 1)
  have hval (u : Z d) : f (rat d u) = ∑ i, a i * (u i:ℚ) := by
    conv_lhs => rw [← span_coords (rat d u),map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm];rfl
  have ha : a ∈ (evalQ v).ker := by
    apply LinearMap.mem_ker.mpr
    funext x
    exact (hval (v x)).symm.trans (hs (Submodule.subset_span (Set.mem_range_self x)))
  exact hf ((hval _).trans (h a ha))

lemma test_rank [Fintype X] (v : X → Z d) :
    finrank ℤ (test v).range + finrank ℚ (evalQ v).ker ≤ d := by
  let U := Set.range (fun i => test v (Pi.single i 1))
  have he : (test v).range = Submodule.span ℤ U := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      rw [← span_coords a,map_sum]
      exact Submodule.sum_mem _ (fun i _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨_,rfl⟩
  have hs : Submodule.span ℚ (Extract.rational X '' U) ≤ (evalQ v).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,eval_cast v _⟩
  rw [he,rank_cast U (Set.finite_range _)]
  exact (Nat.add_le_add_right (Submodule.finrank_mono hs) _).trans_eq
    ((evalQ v).finrank_range_add_finrank_ker.trans (by simp [Q]))

def frequency (U : Fin d → ZMod p) (a : Z d) : ZMod p := ∑ i, (a i:ZMod p) * U i

lemma pair_cast [NeZero p] (U : Fin d → ZMod p) (a : Z d) (x : ZMod p) :
    (pair a (gridLift U x) : ZMod p) = frequency U a * x := by
  simp only [pair,gridLift,Int.cast_sum,Int.cast_mul,rep_cast,frequency,sum_mul,mul_assoc]

lemma pair_real [NeZero p] (U : Fin d → ZMod p) (a : Z d) (x : ZMod p) :
    (pair a (gridLift U x) : ℝ) = (p:ℝ) * ∑ i, (a i:ℝ) * center (U i*x) := by
  simp only [pair,gridLift,Int.cast_sum,Int.cast_mul,rep_real,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pair_center [NeZero p] (U : Fin d → ZMod p) (a : Z d) (x : ZMod p)
    (h : |(pair a (gridLift U x):ℝ)| < p/2) :
    (pair a (gridLift U x):ℝ) = (p:ℝ) * center (frequency U a * x) := by
  have hh : |(rep (frequency U a * x):ℝ)| ≤ p/2 := by
    rw [rep_real,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (center_bound _) (Nat.cast_nonneg p)).trans_eq (by ring)
  rw [← rep_real]
  exact congrArg Int.cast (Extract.exact_mod
    ((pair_cast U a x).trans (rep_cast _).symm) ((abs_sub _ _).trans_lt (by linarith)))

#print axioms test_rank
#print axioms recover
end Saturate
end Cyclic.Orders.NearFour.Exact
end
