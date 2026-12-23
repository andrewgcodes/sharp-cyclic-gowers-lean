import OrdersMenuCost

noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour.Anchor (read read_apply)
namespace Sheet
variable {I H V : Type} [AddCommGroup V] {d n k : ℕ} (M : Sheet I H V d)

lemma zero (n : ℕ) : M.admissible n 0 := by
  have hv : ev M.cols 0 = 0 := by simp [ev]
  refine ⟨0,0,0,0,by simp,fun i => ?_,fun i => ?_,fun i => ?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simpa only [hv,smul_zero,add_zero] using (Integral.zero (I:=I))
  · simpa only [map_zero,sub_zero] using (Integral.zero (I:=H))
  · simpa only [hv,map_zero,sub_zero] using (Integral.zero (I:=H))
  · rw [hv,show ((0:I → ℝ),(0:H → ℝ)) = 0 from rfl,map_zero,smul_zero,add_zero]

theorem add_words {J : Type} [Fintype J] (f : J → V) (hf : ∀ j, M.admissible n (f j))
    (hk : Fintype.card J ≤ 2^k) : M.admissible (k+n) (∑ j, f j) := by
  choose z x a b hz hx ha hb hc he hq hv using hf
  let w := fun j => ev M.cols (z j)
  have hs : ev M.cols (∑ j, z j) = ∑ j, w j := by
    simpa only [w,ev,read_apply] using map_sum (NearFour.Anchor.read M.cols) z univ
  refine ⟨∑ j, z j,∑ j, x j,∑ j, a j,∑ j, b j,?_,Bounded.sum hx hk,Bounded.sum ha hk,
    Bounded.sum hb hk,?_,?_,?_,?_⟩
  · intro i
    rw [Finset.sum_apply,pow_add]
    apply (Int.natAbs_sum_le ..).trans
    apply (sum_le_sum (fun j _ => hz j i)).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hk
  · rw [hs,smul_sum,← sum_add_distrib]
    exact Integral.sum (fun j _ => hc j)
  · rw [map_sum,← sum_sub_distrib]
    exact Integral.sum (fun j _ => he j)
  · rw [hs,map_sum,← sum_sub_distrib]
    exact Integral.sum (fun j _ => hq j)
  rw [hs,show ((∑ j, x j),(∑ j, a j)) = ∑ j, (x j,a j) by
      apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum],
    show ((∑ j, w j),(∑ j, b j)) = ∑ j, (w j,b j) by
      apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum],
    map_sum,map_sum,smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => hv j

variable [Fintype I] [Fintype H] [Module ℝ V]

theorem private_box (A : ℕ) (hn : 2 ≤ n)
    (hsize : (A+6)*size I H d + 1 ≤ (2^n)^3) :
    ∃ m ≤ (A+6)*size I H d, ∃ U : Fin m → V,
      ∀ v, M.admissible (A*n) v → IBox (8*n) U v := by
  obtain ⟨T,hT,hc⟩ := M.cost (5*n+A*n)
  apply Short.real_box (S:={v | M.admissible (A*n) v}) hn (M.zero _) hsize T
  · intro v hv
    obtain ⟨f,hf,rfl⟩ := (sums_iff v).mp hv
    exact hc _ (M.add_words f hf (by rw [Fintype.card_fin,mul_comm 5,pow_mul]))
  apply hT.trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← Nat.mul_assoc n, Nat.mul_add n, Nat.mul_comm n A]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms private_box
end Sheet
end Cyclic.Orders.Joint.Menu
end
