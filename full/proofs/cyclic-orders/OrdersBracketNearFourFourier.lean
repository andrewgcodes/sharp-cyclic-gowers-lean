import OrdersNearFourDefs
import OrdersPeel
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Conversion of Fourier observation mass into the size of the
common difference set. Work on one good row of the pair average;
on that row subtraction is injective. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace Kernel

open scoped Pointwise BigOperators
variable {G I : Type} [Fintype G] [AddCommGroup G] {a : ℕ}

lemma moment_le_one (P : Law G) (y : Fourier.Char G) :
    ‖∑ z, (P.mass z:ℂ) * y z‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  exact le_of_eq (by
    simp only [norm_mul,AddChar.norm_apply,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (P.nn _),P.total])

lemma heavy_row {X : Type} {S : Finset X} (hS : S.Nonempty)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1)
    (h : eps (A*n) ≤ 𝔼 x ∈ S, f x ^ 2) (hn : 2 ≤ n) :
    S.card ≤ 2^((A+1)*n)*(S.filter (fun x => eps ((A+1)*n) ≤ f x)).card := by
  let T := S.filter (fun x => eps ((A+1)*n) ≤ f x)
  let t := eps ((A+1)*n)
  have ht : 0 < t := eps_pos _
  have hhalf : t+t ≤ eps (A*n) := by
    have hc : t ≤ eps (A*n+1) := eps_le (by rw [add_mul]; omega)
    apply (add_le_add hc hc).trans
    rw [eps,eps,pow_succ]
    exact le_of_eq (by ring)
  have hb (x : X) : f x ^ 2 ≤ t + (if t ≤ f x then 1 else 0) := by
    rw [sq]
    refine (mul_le_of_le_one_right (hf x) (hu x)).trans ?_
    split
    · exact (hu x).trans (le_add_of_nonneg_left ht.le)
    · next hlt => rw [add_zero]; exact (lt_of_not_ge hlt).le
  have hh := (hhalf.trans h).trans (expect_le_expect (fun x _ => hb x))
  rw [Finset.expect_add_distrib,Finset.expect_const hS,add_le_add_iff_left,
    Finset.expect_eq_sum_div_card,Finset.sum_boole] at hh
  have hpos : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  change 1/(2:ℝ)^((A+1)*n) ≤ (T.card:ℝ) / S.card at hh
  rw [div_le_div_iff₀ (by positivity) hpos,one_mul,mul_comm] at hh
  exact_mod_cast hh

theorem many_differences (hn : 2 ≤ n) (S : Finset (Fourier.Char G)) (hS : S.Nonempty)
    (P : Law G) (R : I → Prop) (B : I → G → Prop)
    (h : eps (A*n) ≤ 𝔼 x ∈ S, 𝔼 y ∈ S, ‖∑ z, (P.mass z:ℂ)*(x-y) z‖^2)
    (hb : ∀ i, R i → ∀ w, B i w → ∀ y : Fourier.Char G,
      ‖y w-1‖ * ‖∑ z, (P.mass z:ℂ)*y z‖ ≤ eps ((a+A+2)*n)) :
    S.card ≤ 2^((A+1)*n) * ((S-S).filter
      (fun y => ∀ i, R i → ∀ w, B i w → ‖y w - 1‖ ≤ eps (a*n))).card := by
  obtain ⟨x,hx,he⟩ := exists_le_of_le_expect hS h
  let f := fun y : Fourier.Char G => ‖∑ z, (P.mass z:ℂ)*(x-y) z‖
  refine (heavy_row hS f (fun _ => norm_nonneg _) (fun _ => moment_le_one P _) he hn).trans ?_
  apply Nat.mul_le_mul_left
  refine card_le_card_of_injOn (fun y => x-y) ?_ ?_
  · intro y hy
    obtain ⟨hy,hf⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨sub_mem_sub hx hy,?_⟩
    intro i hi w hw
    apply le_of_mul_le_mul_right _ (eps_pos ((A+1)*n))
    refine (mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans ?_
    refine (hb i hi w hw (x-y)).trans ?_
    have hidx : a*n+(A+1)*n ≤ (a+A+2)*n := by rw [add_mul,add_mul,add_mul]; omega
    refine (eps_le hidx).trans_eq ?_
    rw [eps,eps,eps,pow_add,one_div,one_div,one_div,mul_inv]
  intro y _ z _ hyz
  exact sub_right_inj.mp hyz

#print axioms heavy_row
#print axioms many_differences
end Kernel
end Cyclic.Orders.NearFour
end
