import DescentSharp

/-! Dense sets in the two digit grids have n independent left digits
whose right fibres each have cardinality at least b^(n-1). -/
noncomputable section
namespace Cyclic.DescentSide
open Counting DescentSharp Finset
open scoped Classical
set_option autoImplicit false

variable {n b : ℕ}

def fibre (E : Set (Grid n b)) (x : Word n b) := {y : Word n b | (x,y) ∈ E}

def heavy (E : Set (Grid n b)) (x : Word n b) :=
  size (Word n b) ≤ num (fibre E x) * (b:ℝ)

lemma heavy_large {E : Set (Grid n b)} (h : DescentSharp.Dense E) :
    size (Word n b) < num (heavy E) * (b:ℝ) := by
  let W := Word n b
  have hu : num E * (b:ℝ) ≤ size W * size W + num (heavy E) * (size W * b) := by
    change num (fun t : W × W => (t.1,t.2) ∈ E) * (b:ℝ) ≤ _
    rw [num_pairs (fun x y => (x,y) ∈ E),sum_mul]
    apply sum_upper
    · intro x hx
      exact (not_le.mp hx).le
    · intro x _
      exact le_add_of_nonneg_of_le (size_nonneg W)
        (mul_le_mul_of_nonneg_right (num_le _) (by positivity))
  have hl := lt_of_lt_of_le h hu
  rw [size_prod] at hl
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_right hn (size_nonneg W)
  change 2 * (size W * size W) < size W * size W + num (heavy E) * (size W * b) at hl
  linarith only [hl,hh]

lemma dual_formula (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) (v : Fin n → ℚ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  have he : ∑ i, v i • (Pi.single i 1 : Fin n → ℚ) = v := by
    simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using univ_sum_single v
  conv_lhs => rw [← he,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]

lemma heavy_span {E : Set (Grid n b)} (h : DescentSharp.Dense E) :
    Submodule.span ℚ (Set.range (fun x : Subtype (heavy E) => digit x.val)) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro v
  by_contra hv
  obtain ⟨f,hf,hs⟩ := Submodule.exists_le_ker_of_notMem hv
  let c := fun i => f (Pi.single i 1)
  have hi : ∃ i, c i ≠ 0 := by
    by_contra! hc
    rw [dual_formula] at hf
    exact hf (sum_eq_zero fun i _ => by rw [show f (Pi.single i 1) = 0 from hc i,zero_mul])
  obtain ⟨i,hi⟩ := hi
  have hz : num (heavy E) ≤ num (fun x : Word n b => dot c x = 0) := by
    apply num_mono
    intro x hx
    have he : f (digit x) = 0 := hs (Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)
    rw [dual_formula] at he
    exact he
  exact (heavy_large h).not_ge ((mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg b)).trans
    (dot_bound hi))

theorem independent_left {E : Set (Grid n b)} (h : DescentSharp.Dense E) :
    ∃ X : Fin n → Word n b, (∀ i, heavy E (X i)) ∧
      LinearIndependent ℚ (fun i => digit (X i)) := by
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℚ
    (fun x : Subtype (heavy E) => digit x.val)
  let _ := Fintype.ofInjective a ha
  have hk := finrank_span_eq_card hi
  rw [hs,heavy_span h,finrank_top,Module.finrank_pi,Fintype.card_fin] at hk
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hk.symm).symm
  exact ⟨fun i => (a (e i)).val,fun i => (a (e i)).property,hi.comp e e.injective⟩

abbrev Choices (E : Set (Grid n b)) (X : Fin n → Word n b) :=
  (i : Fin n) → ↥(fibre E (X i))

lemma heavy_card {E : Set (Grid n b)} {x : Word n b} (hn : 1 ≤ n) (hb : 0 < b)
    (h : heavy E x) : b^(n-1) ≤ Fintype.card (fibre E x) := by
  have he : num (fibre E x) = (Fintype.card (fibre E x) : ℝ) := by
    change num (fun y => y ∈ fibre E x) = _
    rw [num,Fintype.card_subtype]
  unfold heavy at h
  rw [he,size,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  have h' : b^n ≤ Fintype.card (fibre E x) * b := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ hb
  rw [← pow_succ,Nat.sub_add_cancel hn]
  exact h'

theorem many_choices {E : Set (Grid n b)} {X : Fin n → Word n b} (hn : 1 ≤ n)
    (hb : 0 < b) (hX : ∀ i, heavy E (X i)) :
    b^((n-1)*n) ≤ Fintype.card (Choices E X) := by
  unfold Choices
  rw [Fintype.card_pi,pow_mul]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod' (s := univ) (fun i _ => heavy_card hn hb (hX i))

#print axioms independent_left
#print axioms many_choices

end Cyclic.DescentSide
