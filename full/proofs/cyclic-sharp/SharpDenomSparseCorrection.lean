import SharpDenomSparseWedge

/-! Polarization and the integral quadratic correction. The latter
applies to every symmetric integral form, without a divisibility
assumption on its entries. -/

noncomputable section
namespace Cyclic.Sharp.Sparse
open Finset
open scoped Classical Matrix
set_option autoImplicit false

variable {ι κ R : Type} {r : ℕ}
variable {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}


section
variable [CommRing R] [Fintype κ]

theorem lin_add (a : κ → ℤ) (x y : κ → R) : lin a (x+y) = lin a x + lin a y := by
  simp only [lin,Pi.add_apply,mul_add,sum_add_distrib]

theorem bil_add_left (E : Matrix κ κ ℤ) (x y z : κ → R) :
    bil E (x+y) z = bil E x z + bil E y z := by
  simp only [bil,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

theorem bil_add_right (E : Matrix κ κ ℤ) (x y z : κ → R) :
    bil E x (y+z) = bil E x y + bil E x z := by
  simp only [bil,Pi.add_apply,mul_add,sum_add_distrib]

theorem bil_sub (D E : Matrix κ κ ℤ) (x y : κ → R) :
    bil (D-E) x y = bil D x y - bil E x y := by
  simp only [bil,Matrix.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]

theorem bil_symm {E : Matrix κ κ ℤ} (h : Eᵀ = E) (x y : κ → R) :
    bil E x y = bil E y x := by
  unfold bil
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  have he : E j k = E k j := congrArg (fun A : Matrix κ κ ℤ => A k j) h
  rw [he,mul_right_comm]

theorem bil_cross (a b : Fin r → κ → ℤ) (x y : κ → R) :
    bil (cross a b) x y = ∑ u, lin (a u) x * lin (b u) y := by
  simp only [bil,cross,Matrix.of_apply,Int.cast_sum,Int.cast_mul,lin,
    sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem Whole.add {x y : R} (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by simp⟩

theorem Whole.sub {x y : R} (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by simp⟩

theorem lin_integral (a : κ → ℤ) {x : κ → R} (hx : ∀ j, Whole (x j)) :
    Whole (lin a x) := by
  unfold Whole at hx
  choose z hz using hx
  exact ⟨∑ j, a j*z j,by simp only [lin,Int.cast_sum,Int.cast_mul,hz]⟩

theorem bil_integral (E : Matrix κ κ ℤ) {x y : κ → R}
    (hx : ∀ j, Whole (x j)) (hy : ∀ j, Whole (y j)) : Whole (bil E x y) := by
  unfold Whole at hx hy
  choose u hu using hx
  choose v hv using hy
  exact ⟨∑ j, ∑ k, E j k*u j*v k,by simp only [bil,Int.cast_sum,Int.cast_mul,hu,hv]⟩

end

variable [Field R] [CharZero R] [Fintype κ]

theorem correction_add {E : Matrix κ κ ℤ} (h : Eᵀ = E) (x y : κ → R) :
    correction E (x+y) = correction E x + correction E y + bil E x y := by
  simp only [correction,bil_add_left,bil_add_right,Pi.add_apply,mul_add,sum_add_distrib]
  rw [bil_symm h y x]
  ring

theorem correction_single (E : Matrix κ κ ℤ) (j : κ) (a : ℤ) :
    Whole (correction E (Pi.single j (a:R) : κ → R)) := by
  have hd : ∃ z : ℤ, a * (a-1) = 2*z :=
    even_iff_exists_two_mul.mp (Int.even_mul_pred_self a)
  obtain ⟨z,hz⟩ := hd
  have he : (a:R) * ((a:R)-1) = 2*(z:R) := by exact_mod_cast hz
  refine ⟨E j j*z,?_⟩
  simp [correction,bil,Pi.single_apply,mul_ite,ite_mul]
  rw [div_eq_iff (by norm_num : (2:R) ≠ 0)]
  calc
    _ = (E j j:R)*((a:R)*((a:R)-1)) := by ring
    _ = _ := by rw [he]; ring

theorem correction_integral {E : Matrix κ κ ℤ} (h : Eᵀ = E) {x : κ → R}
    (hx : ∀ j, Whole (x j)) : Whole (correction E x) := by
  let u := fun j => (Pi.single j (x j) : κ → R)
  have hu (j k) : Whole (u j k) := by
    by_cases he : k = j
    · subst k
      simpa only [u,Pi.single_eq_same] using hx j
    · exact ⟨0,by simp [u,he]⟩
  have hf (s : Finset κ) :
      (∀ j, Whole ((∑ k ∈ s, u k) j)) ∧ Whole (correction E (∑ k ∈ s, u k)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,by simp⟩,⟨0,by simp [correction,bil]⟩⟩
    | @insert j s hj ih =>
      rw [sum_insert hj,correction_add h]
      have hc : Whole (correction E (u j)) := by
        obtain ⟨a,ha⟩ := hx j
        unfold u
        rw [ha]
        exact correction_single _ _ _
      exact ⟨fun k => (hu j k).add (ih.1 k),
        (hc.add ih.2).add (bil_integral E (hu j) ih.1)⟩
  simpa only [u,Finset.univ_sum_single] using (hf univ).2

#print axioms bil_cross
#print axioms correction_add
#print axioms correction_integral
end Cyclic.Sharp.Sparse
end
