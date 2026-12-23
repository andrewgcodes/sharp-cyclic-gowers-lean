import DenomReturnVariable

/-! Eliminate the rows of small mass with a union bound over records.
No partition by a preferred representation is required. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}


variable {G : Type} [AddCommGroup G] [Fintype G]

def recordBits (m b : ℕ) := (m+2)*m+b+(m+2)
def rowBits (a m b : ℕ) := (a+1)+recordBits m b

theorem record_count {S : Finset ℝ} (hs : len S ≤ 2^b) (hd : d ≤ m) :
    len (Scalar.tuples (Scalar.levels m) d ×ˢ S) ≤ 2^(recordBits m b) := by
  have ht : len (Scalar.tuples (Scalar.levels m) d) ≤ 2^((m+2)*m) := by
    have hh : (Scalar.tuples (Scalar.levels m) d).card ≤ 2^((m+2)*m) := by
      rw [Scalar.tuples_card,pow_mul]
      exact (Nat.pow_le_pow_left (Scalar.levels_card _) d).trans
        (Nat.pow_le_pow_right (by positivity) hd)
    unfold len
    exact_mod_cast hh
  rw [len_prod]
  apply (mul_le_mul ht hs (len_nonneg _) (by positivity)).trans
  rw [← pow_add,recordBits]
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)

theorem prune_records {X Y : Type} [Fintype X] [Nonempty X] (E : X → Prop)
    (T : Finset Y) (R : Y → X → Prop)
    (he : 1/2^a ≤ pr E) (ht : len T ≤ 2^b)
    (hc : ∀ x, E x → ∃ y ∈ T, R y x) :
    1/2^(a+1) ≤ pr (fun x => E x ∧ ∃ y ∈ T, 1/2^(a+1+b) ≤ pr (R y) ∧ R y x) := by
  let F := T.filter fun y => ¬ 1/2^(a+1+b) ≤ pr (R y)
  have hm : pr (fun x => ∃ y ∈ F, R y x) ≤ 1/2^(a+1) := by
    apply (pr_finset _ _).trans
    have h (y) (hy : y ∈ F) : pr (R y) ≤ 1/2^(a+1+b) := (lt_of_not_ge (mem_filter.mp hy).2).le
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right ((len_mono (show F ⊆ T from filter_subset _ _)).trans ht)
      (by positivity : (0:ℝ) ≤ 1/2^(a+1+b))).trans_eq
    rw [pow_add 2 (a+1)]
    field_simp
  let P := fun x => ∃ y ∈ T, 1/2^(a+1+b) ≤ pr (R y) ∧ R y x
  have hfail : pr (fun x => E x ∧ ¬ P x) ≤ 1/2^(a+1) := by
    apply le_trans _ hm
    apply pr_mono
    rintro x ⟨hx,hf⟩
    obtain ⟨y,hy,hx'⟩ := hc x hx
    exact ⟨y,mem_filter.mpr ⟨hy,fun hz => hf ⟨y,hy,hz,hx'⟩⟩,hx'⟩
  apply le_trans _ (pr_subtract he hfail)
  rw [pow_succ]
  field_simp
  linarith

theorem constant_box {f : G → ℝ} {S : Finset ℝ} {E : G → Prop}
    (h : Vary m f) (he : 1/2^a ≤ pr E) (hs : len S ≤ 2^b)
    (hv : ∀ u, E u → f u ∈ S) (hp : Nat.Prime p) (ht : 2^(rowBits a m b) < p)
    (hann : ∀ x : G, p^e • x = 0) :
    ∃ k ≤ rowBits a m b * rowBits a m b, ∃ W : Fin k → ℝ,
      1/2^(a+1) ≤ pr (fun u => E u ∧ IBox (activeBits (rowBits a m b)) W (f u)) := by
  let n := rowBits a m b
  have hn : 2 ≤ n := by unfold n rowBits recordBits; omega
  have hm : m ≤ n := by unfold n rowBits recordBits; omega
  obtain ⟨d,hd,Y,α,hY,hf⟩ := h
  let z := fun x i => Y i x
  have hz (x i) : |z x i| ≤ (2:ℚ)^n := ((hY i).mono hm).1 x
  have hz' (x y i) : ∃ a : ℤ, defect z x y i = (a:ℚ) := (hY i).2 x y
  obtain ⟨k,hk,W,hW⟩ := active_rows hn (hd.trans hm) hp ht hann hz hz' α
  let T := Scalar.tuples (Scalar.levels m) d ×ˢ S
  let R := fun (y : (Fin d → ℤ) × ℝ) u => ev (row z α u) y.1 = y.2 ∧ f u = y.2
  have hc (u) (hu : E u) : ∃ y ∈ T, R y u := by
    obtain ⟨c,hc,hc'⟩ := hf u
    have hm' : c ∈ Scalar.tuples (Scalar.levels m) d := by
      apply Fintype.mem_piFinset.mpr
      intro i
      rw [Scalar.levels,mem_Icc]
      have hci := hc i
      omega
    exact ⟨(c,f u),mem_product.mpr ⟨hm',hv u hu⟩,hc'.symm,rfl⟩
  have hpr := prune_records E T R he (record_count hs hd) hc
  refine ⟨k,hk,W,hpr.trans (pr_mono ?_)⟩
  rintro u ⟨hu,⟨c,v⟩,ht',hc,h₁,h₂⟩
  have hm' : c ∈ Scalar.tuples (Scalar.levels m) d := (mem_product.mp ht').1
  have ha : Active n z α c := by
    refine ⟨?_,v,hc.trans (pr_mono fun _ h => h.1)⟩
    intro i
    have hi := Fintype.mem_piFinset.mp hm' i
    rw [Scalar.levels,mem_Icc] at hi
    exact (show (c i).natAbs ≤ 2^m by omega).trans (Nat.pow_le_pow_right (by decide) hm)
  exact ⟨hu, show IBox (activeBits n) W (f u) by
    rw [h₂,← h₁]
    exact hW c ha u⟩

#print axioms constant_box
end Cyclic.Denom.Return
end
