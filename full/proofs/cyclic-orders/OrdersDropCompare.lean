import OrdersDropSample

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V U : Type} [AddCommGroup H] [Fintype H]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] {s K n l : ℕ}

lemma small_slope (hs : 1 ≤ s) (hK : 1 ≤ K) (hn : 2 ≤ n) :
    (1 / ((2*K:ℝ)*n))^s * ((K*n^s:ℕ):ℝ) ≤ 1/2 := by
  have hc : 2 * K ≤ (2*K)^s := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 2*K by omega) hs
  have hc' : 2 * (K:ℝ) ≤ (2*K)^s := by exact_mod_cast hc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hc' (pow_nonneg hn'.le s)]

abbrev Trio (H : Type) := H × H × H

def total (w : Trio H) := w.1 + w.2.1 + w.2.2

def assemble (u : H) (y : H × H) : Trio H := (y.1,y.2,u-(y.1+y.2))

def move (w : Trio H) (h : H × H) : Trio H :=
  (w.1 + h.1,w.2.1 + h.2,w.2.2 + -(h.1+h.2))

def coordinates : Trio H ≃ Trio H where
  toFun z := assemble z.1 z.2
  invFun w := (total w,w.1,w.2.1)
  left_inv := by rintro ⟨u,x,y⟩; simp [assemble,total]
  right_inv := by rintro ⟨a,b,c⟩; simp [assemble,total]

omit [Fintype H] in
lemma move_total (w : Trio H) (h : H × H) : total (move w h) = total w := by
  simp only [total,move]; abel

omit [Fintype H] in
lemma move_coord (w : Trio H) (h : H × H) :
    assemble (total w) ((w.1,w.2.1)+h) = move w h := by
  simp only [assemble,total,move,Prod.fst_add,Prod.snd_add,Prod.mk.injEq,true_and]
  abel

lemma compare_totals (P : Trio H → Prop) (hP : eps l ≤ pr P)
    (M : Trio H → U →ₗ[ℚ] V) (hd : finrank ℚ U ≤ K*n^s)
    (hs : 1 ≤ s) (hK : 1 ≤ K) (hn : 2 ≤ n) :
    ∃ (W : H → Submodule ℚ V) (j : Fin s → H × H) (Q : Trio H → Prop),
      (∀ x, finrank ℚ (W x) ≤ (K*(2*K))*n^(s+1)) ∧
      eps ((l+1)*(s+1)+1) ≤ pr Q ∧
      ∀ w, Q w → P w ∧ (∀ i, P (move w (j i))) ∧
        ∀ v, (∀ i, M w v = M (move w (j i)) v) → M w v ∈ W (total w) := by
  have hp : eps l ≤ pr (fun z : H × H × H => P (assemble z.1 z.2)) :=
    hP.trans_eq (pr_equiv coordinates P).symm
  have hα : 0 < 1/((2*K:ℝ)*n) := by
    have : 0 < K := by omega
    have : 0 < n := by omega
    positivity
  obtain ⟨W,j,Q,hW,hq,h⟩ := sample (fun u y => P (assemble u y)) hp
    (fun u y => M (assemble u y)) hd hα (small_slope hs hK hn)
  refine ⟨W,j,fun w => Q (total w) (w.1,w.2.1),fun x => ?_,
    hq.trans_eq (pr_equiv coordinates.symm (fun z => Q z.1 z.2)).symm,fun w hw => ?_⟩
  · have hw' := hW x
    rw [one_div,div_inv_eq_mul] at hw'
    have he : (finrank ℚ (W x):ℝ) ≤ ↑(K*(2*K)*n^(s+1)) := by
      refine hw'.trans_eq ?_
      push_cast
      ring
    exact_mod_cast he
  · have he : assemble (total w) (w.1,w.2.1) = w := coordinates.apply_symm_apply w
    simpa only [he,move_coord] using h (total w) (w.1,w.2.1) hw

end Cyclic.Orders.Drop
end
