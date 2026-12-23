import OrdersControlNearFourShear
import OrdersControlNearFourParallel
import OrdersDescentNearFour

/-! A single affine diagonal of a parallel sampled array. The number
of families is at most six, and the clock size is quadratic in their
common width. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock

lemma width {A b t : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (_ht : 2 ≤ t) :
    (↑(A*t^(b+1)) : ℝ) ≤ 2^(2*(A*t^b)) := by
  have h : t ≤ A*t^b := (Nat.le_self_pow (by omega) _).trans
    (Nat.le_mul_of_pos_left _ hA)
  have he : A*t^b ≤ 2^(A*t^b) := Nat.lt_two_pow_self.le
  rw [two_mul,pow_add (2:ℝ)]
  exact_mod_cast (show A*t^(b+1) ≤ 2^(A*t^b)*2^(A*t^b) by
    rw [pow_succ,← mul_assoc]
    exact Nat.mul_le_mul he (h.trans he))

lemma num_bits {A b t C : ℕ} (_hA : 1 ≤ A) (ht : 2 ≤ t) :
    2*((2:ℝ)^(2*(A*t^b)))^C ≤ 2^((4320*A^2+(1+2*A*C))*t^b) := by
  rw [← pow_mul,← pow_succ']
  apply pow_le_pow_right₀ (by norm_num)
  have ht' : 1 ≤ t^b := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 2*(A*t^b)*C + t^b := Nat.add_le_add_left ht' _
    _ = (1+2*A*C)*t^b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

lemma total_dim {A b t k C : ℕ} (hk : k ≤ 3) {e : Fin (2*k) → ℕ}
    (hd : ∀ i, e i ≤ 720*(A*t^(b+1))^2) :
    (∑ i, e i) ≤ (4320*A^2+(1+2*A*C))*t^(2*(b+1)) := by
  refine (Finset.sum_le_sum (fun i _ => hd i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  calc
    _ ≤ 6 * (720*(A*t^(b+1))^2) := Nat.mul_le_mul_right _ (by omega)
    _ = 4320*A^2*t^(2*(b+1)) := by
      rw [mul_pow,← pow_mul,Nat.mul_comm (b+1) 2];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end Clock

theorem compile (b : ℕ) (hb : 1 ≤ b) : Compile b := by
  obtain ⟨C,hC,h⟩ := shear_pull_uniform
  intro A hA
  refine ⟨4320*A^2+(1+2*A*C),by omega,?_⟩
  intro t p k _ ht hk hk' g hg hp a φ
  have : Nonempty (Fin (2*k)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨r,s,m,hm,hsize,_,u,hu,hg'⟩ := hp.affine a φ
  let B := (2:ℝ)^(2*(A*t^b))
  have hB : 2 ≤ B := le_self_pow₀ (by norm_num) (by positivity)
  have hR : (↑(A*t^(b+1)):ℝ) ≤ B := Clock.width hA hb ht
  let G := fun i => (shear (r i) (s i)).model (m i)
  choose e hd J hs hr hp' hu' using fun i =>
    h (hsize i).1 (hsize i).2.1 (hsize i).2.2 hB hR
  have hB' : 0 ≤ B := by linarith
  unfold Track
  intro N _ v q
  refine Clock.assemble (p := p) (N := N) (n := (4320*A^2+(1+2*A*C))*t^b) (D := (4320*A^2+(1+2*A*C))*t^(2*(b+1))) G J u hu hB' (pow_nonneg hB' C) (Clock.num_bits hA ht)
    (Clock.total_dim hk' hd) hs hr hp' hu' (fun x => (g (a + φ x) : ℂ)) ?_ ?_ v q
  · intro x
    simp only [Complex.norm_real,Real.norm_eq_abs]
    exact hg _
  intro x y δ hδ he
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (hg' x y δ hδ he).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) hδ)

#print axioms compile
end Cyclic.Orders.NearFour
end
