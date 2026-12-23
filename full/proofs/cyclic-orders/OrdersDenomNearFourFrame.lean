import OrdersDenomNearFourCount

/-! A maximal family with no small relation gives denominators at most
the square root of the bit budget. Its factorial clears all of them.
This construction uses no regularity of the initial coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Anchor
open Finset
open scoped Classical Pointwise
set_option autoImplicit false

variable {n d m s : ℕ} {V : Type} [AddCommGroup V]

lemma read_cons (e : V) (u : Fin m → V) (x : Fin (m+1) → Fin (s+1)) :
    read (Fin.cons e u) (input s x) =
      (x 0).val • e + read u (input s (fun i => x i.succ)) := by
  rw [read_apply,Fin.sum_univ_succ,read_apply]
  simp only [Fin.cons_zero,Fin.cons_succ,input,natCast_zsmul]

lemma relation {u : Fin m → V} (hf : Free s u) {e : V} (he : ¬Free s (Fin.cons e u)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ s ∧ ∃ z : Z m, (∀ i, (z i).natAbs ≤ s) ∧ q • e = read u z := by
  unfold Free Function.Injective at he
  push Not at he
  obtain ⟨x,y,he,hne⟩ := he
  rw [read_cons,read_cons] at he
  have haux (v w : Fin (m+1) → Fin (s+1))
      (h : (v 0).val • e + read u (input s (fun i => v i.succ)) =
        (w 0).val • e + read u (input s (fun i => w i.succ)))
      (ht : (w 0).val < (v 0).val) :
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ s ∧ ∃ z : Z m, (∀ i, (z i).natAbs ≤ s) ∧ q • e = read u z := by
    refine ⟨(v 0).val-(w 0).val,by omega,by omega,
      input s (fun i => w i.succ) - input s (fun i => v i.succ),?_,?_⟩
    · intro i
      simp only [Pi.sub_apply,input]
      omega
    rw [map_sub,sub_nsmul e ht.le]
    rw [← sub_eq_add_neg,sub_eq_sub_iff_add_eq_add]
    exact h.trans (add_comm _ _)
  rcases lt_trichotomy (x 0).val (y 0).val with h|h|h
  · exact haux y x he.symm h
  · rw [h] at he
    have hh : (fun i : Fin m => x i.succ) = (fun i => y i.succ) := hf (add_left_cancel he)
    exact (hne (funext (fun i => Fin.cases (Fin.ext h) (congrFun hh) i))).elim
  exact haux x y he h

lemma clear {u : Fin m → V} (hf : Free n.sqrt u) {e : V}
    (he : ¬Free n.sqrt (Fin.cons e u)) :
    ∃ z : Z m, (∀ i, (z i).natAbs ≤ 2^(2*n)) ∧ n.sqrt.factorial • e = read u z := by
  obtain ⟨q,hq,hq',z,hz,he⟩ := relation hf he
  let c := n.sqrt.factorial / q
  have h : c*q = n.sqrt.factorial := by
    rw [Nat.mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_factorial hq hq')
  refine ⟨c • z,?_,?_⟩
  · intro i
    rw [Pi.smul_apply,← natCast_zsmul,smul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast,
      two_mul,pow_add]
    exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans (factorial_le n))
      ((hz i).trans ((Nat.sqrt_le_self _).trans Nat.lt_two_pow_self.le))
  rw [map_nsmul,← he,← mul_smul]
  rw [h]

structure Frame (n : ℕ) (S : Finset (Z d)) (u : Fin m → Z d) : Prop where
  size : m ≤ 16*n^2
  cells : (2*(m+2)+1)^m ≤ 2^(70*n^2)
  mem : ∀ i, u i ∈ S
  bound : ∀ j i, (u j i).natAbs ≤ 2^n
  represent : ∀ e ∈ S, ∃ z : Z m, (∀ i, (z i).natAbs ≤ 2^(2*n)) ∧
    n.sqrt.factorial • e = read u z

theorem frame (hn : 2 ≤ n) (hd : d ≤ n) {S : Finset (Z d)}
    (hb : ∀ x ∈ S, ∀ i, (x i).natAbs ≤ 2^n) :
    ∃ m : ℕ, ∃ u : Fin m → Z d, Frame n S u := by
  let F (m : ℕ) := ∃ u : Fin m → Z d, (∀ i, u i ∈ S) ∧ Free n.sqrt u
  let M := (range (16*n^2+1)).filter F
  have h₀ : M.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Fin.elim0,fun i => Fin.elim0 i,
      fun _ _ _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨m,hm,hmax⟩ := exists_max_image M id h₀
  obtain ⟨hsize,u,hmem,hf⟩ := mem_filter.mp hm
  have hm' := Nat.le_of_lt_succ (mem_range.mp hsize)
  have hu := fun j => hb _ (hmem j)
  have hc := free_count hn hd hm' ((Nat.sqrt_le_self n).trans Nat.lt_two_pow_self.le) hu hf
  have hm'' : m ≤ 7*n^2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (sqrt_large hn) m).trans hc)
  refine ⟨m,u,hm',cell_count hn hm' hc,hmem,hu,?_⟩
  intro e he
  refine clear hf ?_
  intro h
  have hlt : m+1 ≤ 16*n^2 := by
    have : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have ht : ∀ i, (Fin.cons e u : Fin (m+1) → Z d) i ∈ S := by
    intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => simpa only [Fin.cons_succ] using hmem i
  exact Nat.not_succ_le_self m (hmax (m+1)
    (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hlt),_,ht,h⟩))

#print axioms frame
end Cyclic.Orders.NearFour.Anchor
end
