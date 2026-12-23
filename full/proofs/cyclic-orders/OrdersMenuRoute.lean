import OrdersMenuColumns

/-! The coded displacement has short coefficients in a fixed list
of centered lifts together with the ordinary basis. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour.Exact (center center_circle center_bound)
variable {p r n m l : ℕ} {I J : Type}

lemma Bounded.mono {x : I → ℝ} (hx : Bounded n x) (h : n ≤ m) :
    Bounded m x := fun i => (hx i).trans (pow_le_pow_right₀ (by norm_num) h)

lemma Bounded.sub {x y : I → ℝ} (hx : Bounded n x) (hy : Bounded n y) :
    Bounded (n+1) (x-y) := by
  intro i
  rw [Pi.sub_apply,pow_succ,mul_two]
  exact (abs_sub _ _).trans (add_le_add (hx _) (hy _))

variable [Fact (Nat.Prime p)]

def seed (a : I → ZMod p) (T : Sharp.Grid p r) (j : Fin r) (i : I) :=
  center (a i * T j)

def path (a : I → ZMod p) (T : Sharp.Grid p r) (c : Dilation.Strings (2^n) r) :=
  ∑ j, (c j).val • seed a T j

lemma path_reads (a : I → ZMod p) (T : Sharp.Grid p r) (c : Dilation.Strings (2^n) r) :
    Reads a (path a T c) (Dilation.code T c) := by
  intro i
  unfold path Dilation.code
  rw [Finset.sum_apply,map_sum,mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [Pi.smul_apply,map_nsmul,show circle (seed a T j i) = _ from center_circle (a i*T j),
    ← map_nsmul,nsmul_eq_mul]
  congr 1
  ring

lemma path_bound (a : I → ZMod p) (T : Sharp.Grid p r) (c : Dilation.Strings (2^n) r)
    (hr : r ≤ 2^m) : Bounded (m+n) (path a T c) := by
  apply Bounded.sum _ (by simpa using hr : Fintype.card (Fin r) ≤ 2^m)
  intro j i
  rw [Pi.smul_apply,nsmul_eq_mul,abs_mul,Nat.abs_cast]
  have ht : |seed a T j i| ≤ 1 := (center_bound _).trans (by norm_num)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) ht).trans (by exact_mod_cast (c j).isLt.le)

theorem seed_box [Fintype I] [DecidableEq I] (a : I → ZMod p) (T : Sharp.Grid p r)
    (c : Dilation.Strings (2^n) r) {x : I → ℝ} (hr : r ≤ 2^m)
    (hx : Bounded l x) (hc : Reads a x (Dilation.code T c)) :
    IBox (max l (m+n)+1) (Sum.elim (fun i => (Pi.single i 1 : I → ℝ)) (seed a T) ∘
      (Fintype.equivFin (I ⊕ Fin r)).symm) x := by
  have hi := hc.sub (path_reads a T c)
  rw [sub_self] at hi
  obtain ⟨z,hz,he⟩ := int_vector hi.zero
    ((hx.mono (le_max_left _ _)).sub ((path_bound a T c hr).mono (le_max_right _ _)))
  let w := Sum.elim z (fun j => ((c j).val : ℤ))
  let f := Sum.elim (fun i => (Pi.single i 1 : I → ℝ)) (seed a T)
  have hw : ∀ i, (w i).natAbs ≤ 2^(max l (m+n)+1) := by
    rintro (i|j)
    · exact hz i
    exact (c j).isLt.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := layout f w hw
  have eq : (∑ i, w i • f i) = x := by
    rw [Fintype.sum_sum_type]
    have hb : (∑ i, z i • (Pi.single i 1 : I → ℝ)) = x - path a T c := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply,he]
    simp only [w,f,Sum.elim_inl,Sum.elim_inr,hb,natCast_zsmul]
    exact sub_add_cancel _ _
  rw [eq] at h
  exact h

#print axioms seed_box
end Cyclic.Orders.Joint.Menu
end
