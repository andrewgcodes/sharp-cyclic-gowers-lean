import SharpShortDefs
import DescentSharpDigits

/-! An affine hyperplane captures at most 2/b of the bipartite digit
tensors. We use the vertical coordinates of the candidate frequencies. -/
noncomputable section
namespace Cyclic.Sharp.Lower
open Counting Finset
open scoped Classical Pointwise
open Cyclic.DescentSharp (Word Index digit dot row term bilinear bilinear_eq)
set_option autoImplicit false

abbrev Pair (r b : ℕ) := DescentSharp.Grid r b
abbrev dim (r : ℕ) := r*r+1

variable {r b : ℕ}

def vert (a : Index r) : Fin (dim r) := (finProdFinEquiv a).succ

def tensor (t : Pair r b) (a : Index r) : ℤ := (t.1 a.1).val * ((t.2 a.2).val:ℤ)

def freq (t : Pair r b) : Z (dim r) :=
  Fin.cons 0 (fun i => tensor t (finProdFinEquiv.symm i))

@[simp] lemma freq_vert (t : Pair r b) (a : Index r) : freq t (vert a) = tensor t a := by
  simp only [freq,vert,Fin.cons_succ,Equiv.symm_apply_apply]

lemma cast_tensor (t : Pair r b) (a : Index r) : (tensor t a : ℚ) = term a t := by
  simp [tensor,term,digit]

def projects (S : Finset (Z (dim r))) (t : Pair r b) : Prop :=
  ∃ k ∈ S, ∀ a, k (vert a) = tensor t a

def hit (b : ℕ) (S : Finset (Z (dim r))) := univ.filter (projects (b := b) S)

lemma dot_fibre {c : Fin r → ℚ} {i : Fin r} (hi : c i ≠ 0) (s : ℚ) :
    num (fun x : Word r b => dot c x = s) * (b:ℝ) ≤ size (Word r b) := by
  let P := fun x : Word r b => dot c x = s
  let Q := fun _ : Fin b => True
  have hQ : num Q = (b:ℝ) := by simp [num,Q]
  change num P * (b:ℝ) ≤ _
  rw [← hQ,← num_prod]
  apply num_range _ (fun z => Function.update z.1 i z.2)
  rintro ⟨x,u⟩ ⟨y,v⟩ ⟨hx,_⟩ ⟨hy,_⟩ he
  apply Prod.ext
  · have h : ∀ j, j ≠ i → x j = y j := by
      intro j hj
      simpa only [Function.update_of_ne hj] using congrFun he j
    have hd : dot c x = dot c y := hx.trans hy.symm
    unfold dot at hd
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ (fun j => c j * digit y j)
      (mem_univ i)] at hd
    have hr : (∑ j ∈ univ.erase i, c j * digit x j) = ∑ j ∈ univ.erase i, c j * digit y j := by
      apply sum_congr rfl
      intro j hj
      simp only [digit,h j (mem_erase.mp hj).1]
    rw [hr] at hd
    have hi' := mul_left_cancel₀ hi (add_right_cancel hd)
    funext j
    by_cases hji : j = i
    · subst j
      exact Fin.ext (Nat.cast_injective hi')
    · exact h j hji
  · simpa only [Function.update_self] using congrFun he i

theorem bilinear_fibre {c : Index r → ℚ} {i j : Fin r} (h : c (i,j) ≠ 0) (s : ℚ) :
    num (fun x : Pair r b => bilinear c x = s) * (b:ℝ) ≤ 2 * size (Pair r b) := by
  let W := Word r b
  let P := fun x : W => row c x j = 0
  have hP : num P * (b:ℝ) ≤ size W :=
    DescentSharp.dot_bound (c := fun i => c (i,j)) (i := i) h
  rw [num_pairs (fun x y => bilinear c (x,y) = s),sum_mul,size_prod]
  apply (sum_upper (P := P) (size W) (size W * b) ?_ ?_).trans
  · have hs := mul_le_mul_of_nonneg_right hP (size_nonneg W)
    change size W * size W + num P * (size W * b) ≤ 2 * (size W * size W)
    linarith only [hs]
  · intro x hx
    simp only [bilinear_eq]
    exact dot_fibre (i := j) (c := row c x) hx s
  · intro x _
    exact le_add_of_nonneg_of_le (size_nonneg W)
      (mul_le_mul_of_nonneg_right (num_le _) (by positivity))

def vertical (r : ℕ) : VecQ (dim r) →ₗ[ℚ] (Index r → ℚ) where
  toFun k := fun a => k (vert a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma expand (f : (Index r → ℚ) →ₗ[ℚ] ℚ) (v : Index r → ℚ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  have he : ∑ i, v i • (Pi.single i 1 : Index r → ℚ) = v := by
    simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using univ_sum_single v
  conv_lhs => rw [← he,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]

lemma separating {S : Finset (Z (dim r))} (h : rank (diff S) < r^2) :
    ∃ f : (Index r → ℚ) →ₗ[ℚ] ℚ, f ≠ 0 ∧
      ∀ k ∈ S, ∀ l ∈ S, f (vertical r (rat k)) = f (vertical r (rat l)) := by
  let U := Submodule.span ℚ (rat '' (diff S : Set (Z (dim r))))
  have hu : U.map (vertical r) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hm := (Submodule.finrank_map_le (vertical r) U).trans_lt h
    rw [he,finrank_top,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,← sq] at hm
    exact hm.false
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top _ hu
  refine ⟨f,hf,?_⟩
  intro k hk' l hl
  have hkl : rat k - rat l ∈ U := by
    apply Submodule.subset_span
    refine ⟨k-l,sub_mem_sub hk' hl,?_⟩
    funext i
    simp [rat]
  have hh : f (vertical r (rat k - rat l)) = 0 := hk (Submodule.mem_map.mpr ⟨_,hkl,rfl⟩)
  rwa [map_sub,map_sub,sub_eq_zero] at hh

theorem hit_small {S : Finset (Z (dim r))} (h : rank (diff S) < r^2) :
    ((hit b S).card:ℝ) * (b:ℝ) ≤ 2 * size (Pair r b) := by
  obtain ⟨f,hf,he⟩ := separating h
  let c := fun a => f (Pi.single a 1)
  have hc : ∃ a, c a ≠ 0 := by
    by_contra! hz
    apply hf
    apply LinearMap.ext
    intro x
    rw [expand]
    exact sum_eq_zero (fun i _ => by rw [show f (Pi.single i 1) = 0 from hz i,zero_mul])
  obtain ⟨⟨i,j⟩,hc⟩ := hc
  rcases S.eq_empty_or_nonempty with hS | ⟨l,hl⟩
  · subst S
    have hh : hit b (∅ : Finset (Z (dim r))) = ∅ := by ext; simp [hit,projects]
    rw [hh,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by norm_num) (size_nonneg _)
  let s := f (vertical r (rat l))
  have hs : num (projects (b := b) S) ≤ num (fun t : Pair r b => bilinear c t = s) := by
    apply num_mono
    rintro t ⟨k,hk,ht⟩
    unfold s
    rw [← he k hk l hl,expand]
    apply sum_congr rfl
    intro a _
    change c a * term a t = c a * ((k (vert a):ℤ):ℚ)
    rw [ht,cast_tensor]
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans (bilinear_fibre hc s)

#print axioms separating
#print axioms hit_small

end Cyclic.Sharp.Lower
