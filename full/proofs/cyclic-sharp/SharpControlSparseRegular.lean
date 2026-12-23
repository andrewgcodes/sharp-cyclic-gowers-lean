import SharpControlSparseMap

/-! Rationality on rational inputs and continuity of the interpolated
shift homomorphism. Both follow by sampling only finitely many translates. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse Finset
set_option autoImplicit false
variable {d r : ℕ} {ι κ : Type} {G : Model d}

def IsQ (x : ℝ) := ∃ q : ℚ, x = q

namespace IsQ
variable {x y : ℝ}

lemma int (n : ℤ) : IsQ n := ⟨n,by simp⟩
lemma nat (n : ℕ) : IsQ n := ⟨n,by simp⟩

lemma add (hx : IsQ x) (hy : IsQ y) : IsQ (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by simp⟩

lemma sub (hx : IsQ x) (hy : IsQ y) : IsQ (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by simp⟩

lemma mul (hx : IsQ x) (hy : IsQ y) : IsQ (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by simp⟩

lemma div (hx : IsQ x) (hy : IsQ y) : IsQ (x/y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a/b,by simp⟩

lemma sum [Fintype κ] {f : κ → ℝ} (hf : ∀ i, IsQ (f i)) : IsQ (∑ i, f i) := by
  unfold IsQ at hf
  choose q hq using hf
  exact ⟨∑ i, q i,by simp [hq]⟩

lemma linear [Fintype κ] (a : κ → ℤ) {x : κ → ℝ} (hx : ∀ i, IsQ (x i)) :
    IsQ (lin a x) := sum fun i => (int _).mul (hx i)

lemma correction_rat [Fintype κ] (E : Matrix κ κ ℤ) {x : κ → ℝ} (hx : ∀ i, IsQ (x i)) :
    IsQ (correction E x) := by
  have h1 : IsQ (bil E x x) := sum fun i => sum fun j =>
    ((int _).mul (hx i)).mul (hx j)
  exact (h1.sub (sum fun i => (int (E i i)).mul (hx i))).div ⟨2,by simp⟩

end IsQ

lemma rat_int {x : Vec d} (hx : integral x) : RatVec x := by
  intro i
  obtain ⟨m,hm⟩ := hx i
  rw [hm]
  exact IsQ.int _

lemma rat_inv (G : Model d) {x : Vec d} (hx : RatVec x) : RatVec (G.inv x) := by
  suffices ∀ n, RatVec (G.solve x n) from this 3
  intro n
  induction n with
  | zero => exact rat_int integral_zero
  | succ n ih =>
    rw [Model.solve]
    exact fun i => IsQ.sub (ih i) (rat_mul G hx ih i)

lemma axis_rat (i : Fin d) : RatVec (axis i 1) := rat_int (by simpa using axis_int i 1)

namespace Split
variable [Fintype κ] [DecidableEq ι] {τ : ι} {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}
  (S : Split G r τ C) (M : Data C t)

lemma rational_sec {u : Vec r} (hu : RatVec u) : RatVec (S.sec u) := by
  intro i
  rw [linear_expansion]
  apply IsQ.sum
  intro j
  have hj := rat_int (S.sec_int (axis j 1) (by simpa using axis_int j 1))
  exact IsQ.mul (hj i) (hu j)

lemma rational_residue {g : Vec d} (hg : RatVec g) {u : Vec r} (hu : RatVec u) :
    RatVec (S.residue g u) := by
  have ha : RatVec (u + S.a g) := fun i => IsQ.add (hu i) ((S.a_deg i).rational hg)
  exact rat_mul G (rat_inv G (S.rational_sec ha)) (rat_mul G hg (S.rational_sec hu))

variable [Fintype ι]

theorem embed_rational {g : Vec d} (hg : RatVec g) : RatVec (S.embed M g) := by
  have hx (j : κ) : IsQ (S.x g j / M.q) := IsQ.div ((S.x_deg j).rational hg) (IsQ.nat _)
  refine Shift.rational_interpolate τ (a := S.a g) (P := S.values M g)
    (fun i => (S.a_deg i).rational hg) hx (fun i h => ?_) (fun i h => ?_) (fun i u hu => ?_)
  · exact IsQ.linear (M.b i h) hx
  · exact IsQ.linear (M.a i h) hx
  exact IsQ.add ((S.v_deg i).rational (S.rational_residue hg (rat_int hu)))
    (IsQ.correction_rat (M.E i) hx)

theorem embed_continuous : Continuous (S.embed M) := by
  have hx (j : κ) : Continuous (fun g => S.x g j / M.q) :=
    ((S.x_deg j).continuous).div_const _
  have hv (i : ι) (u : Vec r) : Continuous (fun g => S.v (S.residue g u) i) :=
    (S.v_deg i).continuous.comp (S.continuous_residue u)
  refine Shift.continuous_interpolate τ (a := S.a) (P := S.values M)
    S.continuous_a hx (fun i h => ?_) (fun i h => ?_) (fun i u => ?_)
  · exact continuous_finsetSum _ (fun j _ => continuous_const.mul (hx j))
  · exact continuous_finsetSum _ (fun j _ => continuous_const.mul (hx j))
  apply (hv i u).add
  change Continuous (fun g => correction (M.E i) (fun j => S.x g j / M.q))
  unfold correction bil
  exact ((continuous_finsetSum _ (fun j _ => continuous_finsetSum _
      (fun k _ => (continuous_const.mul (hx j)).mul (hx k)))).sub
    (continuous_finsetSum _ (fun j _ => continuous_const.mul (hx j)))).div_const _

#print axioms rational_residue
#print axioms embed_rational
#print axioms embed_continuous
end Split
end Cyclic.Sharp.Transfer
