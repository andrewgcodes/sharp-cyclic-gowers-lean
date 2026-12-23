import OrdersUnitsHighFace

/-! Uniform lowering over all support sizes and all bounded integral
rows on a fixed list. The lower list depends only on the input list.
Its length and the coefficient bit lengths are polynomial at fixed k. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Moments (diff)
open scoped Classical
set_option autoImplicit false

theorem high_single (k j : ℕ) (hj : 1 ≤ j) : HighSingle k j := by
  let n := fun u : Word k => max (j+1) u.card
  choose a _ha h using fun u : Word k => NP.hierarchy j (n u) hj (by unfold n;omega)
  let A := univ.sup a
  let C := k+A+1
  refine ⟨C,by unfold C;omega,?_⟩
  intro H _ L hL f hf
  choose r hr P hp hz using fun u => h u hL hf
  have h₁ : 1 ≤ L := by omega
  have hA (u : Word k) : L^(a u) ≤ L^A :=
    Nat.pow_le_pow_right h₁ (le_sup (f := a) (mem_univ u))
  have hbound (u : Word k) : L^(a u) ≤ L^C :=
    (hA u).trans (Nat.pow_le_pow_right h₁ (by unfold C;omega))
  let I := Σ u, Fin (r u)
  let E := (Fintype.equivFin I).symm
  let Q := fun i => P (E i).1 (E i).2
  have hsize : Fintype.card I ≤ L^C := by
    simp only [I,Fintype.card_sigma,Fintype.card_fin]
    refine (sum_le_sum (s := univ) fun u _ => (hr u).trans (hA u)).trans ?_
    rw [sum_const,smul_eq_mul,card_univ]
    have hcard : Fintype.card (Word k) ≤ L^k := by
      simpa only [Word,Fintype.card_finset,Fintype.card_fin] using Nat.pow_le_pow_left hL k
    refine (Nat.mul_le_mul_right _ hcard).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right h₁ (Nat.le_succ _)
  refine ⟨_,hsize,Q,fun i => (hp _ _).mono (hbound (E i).1),?_⟩
  intro c u hu
  have he : u.card = n u := (max_eq_right hu).symm
  let e := (u.orderEmbOfFin he).toEmbedding
  obtain ⟨z,hz',heq⟩ := hz u (HighFace.restrict e c)
  obtain ⟨ι,hι⟩ := HighFace.insertIndex r u
  have hi (i : Fin (r u)) : Q (ι i) = P u i := by
    have hh : E (ι i) = ⟨u,i⟩ := hι i
    rw [show Q (ι i) = P (E (ι i)).1 (E (ι i)).2 from rfl,hh]
  rw [HighFace.diff_restrict u e (map_orderEmbOfFin_univ u he),heq]
  exact HighFace.extend e c (P u) Q ι hi (z := z) (fun w i =>
    (hz' w i).trans (pow_le_pow_right₀ (by norm_num) (hbound u)))

namespace HighFace
variable {H : Type} [AddCommGroup H] {d k : ℕ}

lemma diff_row (c : Params k H) (u : Word k) (F : Fin d → H → ℝ) (a : Fin d → ℤ) :
    diff u (fun x => ∑ i, (a i:ℝ) * F i x) c =
      ∑ i, (a i:ℝ) * diff u (F i) c := by
  simp only [Moments.diff,Moments.signed,zsmul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem combine (k j : ℕ) (h : HighSingle k j) : HighRows k j := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a+1,by omega,?_⟩
  intro H _ L d hL hd F hF
  choose r hr P hp hz using fun i => h hL (hF i)
  let I := Σ i, Fin (r i)
  let E := (Fintype.equivFin I).symm
  let Q := fun n => P (E n).1 (E n).2
  have hsize : Fintype.card I ≤ L^(a+1) := by
    simp only [I,Fintype.card_sigma,Fintype.card_fin]
    refine (sum_le_sum (s := univ) fun i _ => hr i).trans ?_
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,pow_succ']
    exact Nat.mul_le_mul_right _ hd
  have hbit : L + L^a ≤ L^(a+1) := by
    rw [pow_succ]
    apply (Nat.add_le_add_right (Nat.le_self_pow (by omega : a ≠ 0) L) _).trans
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ hL
  refine ⟨_,hsize,Q,fun i => (hp _ _).mono (by omega : L^a ≤ L^(a+1)),?_⟩
  intro c u hu b hb
  choose z hbound he using fun i => hz i c u hu
  let Z := fun w (i : I) => b i.1 * z i.1 w i.2
  refine ⟨fun w n => Z w (E n),?_,?_⟩
  · intro w n
    simp only [Z,abs_mul]
    refine (mul_le_mul (hb _) (hbound _ _ _) (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hbit
  rw [diff_row]
  simp only [he,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have hEq := Fintype.sum_equiv E
    (fun n => (Z w (E n) : ℝ) * Q n (slot w c))
    (fun i : I => (Z w i:ℝ) * P i.1 i.2 (slot w c)) (fun _ => rfl)
  rw [hEq]
  simp only [I,Fintype.sum_sigma,Z,Int.cast_mul,mul_assoc]

end HighFace

theorem high_rows (k j : ℕ) (hj : 1 ≤ j) : HighRows k j :=
  HighFace.combine k j (high_single k j hj)

#print axioms high_single
#print axioms high_rows
end Cyclic.Orders.Agreement
end
