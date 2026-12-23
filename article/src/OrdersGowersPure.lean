import OrdersGowersPureCross
import OrdersControlPureTorus
import OrdersPartnersCross

/-! Rank of the commutator form of a two-step mode with an arbitrary
central weight. All constants are fixed before the dimension and the
section. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp MeasureTheory
open scoped BigOperators
set_option autoImplicit false

theorem projected_rank :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d s : ℕ} {M : Twist.IMat d} {B : Vec d → Vec d → ℝ}
      {θ : Z d → ℂ} {f : Vec d → ℂ}, 2 ≤ n → Twist.Conditions M B θ f →
      (∀ x, ‖f x‖ ≤ 1) → ∀ i : Primitive d s,
      eps n ≤ (∫ a, ∑' l, Toral.power (haar d) i.torus (Twist.row B f a) l ^ 2 ∂haar d) →
      M.rank ≤ 2*(d-s) + C*n := by
  obtain ⟨C,hC,h⟩ := cross_rank
  refine ⟨C,hC,?_⟩
  intro n d s M B θ f hn hf hb i he
  obtain ⟨a,x,hx⟩ := Pure.cross_selection hf hb i
  have hr := h hn (Pure.section_conditions hf i (x+a)) (Pure.section_conditions hf i x)
    (Pure.section_bound i B hb _) (Pure.section_bound i B hb _) (he.trans hx)
  exact (Pure.rank_restrict i M).trans (Nat.add_le_add_left hr _)

theorem pure_rank (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ} {M : Twist.IMat d} {B : Vec d → Vec d → ℝ}
      {θ : Z d → ℂ} {f : Vec d → ℂ}, 2 ≤ n → Twist.Conditions M B θ f →
      (∀ x, ‖f x‖ ≤ 1) →
      eps n ≤ (∫ a, ‖Toral.avg (haar d) k (Twist.row B f a)‖ ∂haar d) →
      M.rank ≤ C*n^C := by
  obtain ⟨A,hA,h⟩ := Toral.pure_torus k hk
  obtain ⟨R,_,hr⟩ := projected_rank
  let C := 2*A + R*A
  have hAC : A ≤ C := by unfold C; omega
  refine ⟨C,hA.trans hAC,?_⟩
  intro n d M B θ f hn hf hb he
  obtain ⟨s,i,hs,hi⟩ := h hn (Twist.row B f) hf.row_measurable (Pure.row_unit B hb)
    (Pure.row_swap hf) he
  have ht := hn.trans (Nat.le_mul_of_pos_left n hA)
  calc
    M.rank ≤ 2*(d-s) + R*(A*n) := hr ht hf hb i hi
    _ ≤ 2*(A*n^A) + R*(A*n^A) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hs)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)))
    _ = C*n^A := by unfold C; ring
    _ ≤ C*n^C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hAC)

#print axioms projected_rank
#print axioms pure_rank
end Cyclic.Orders.Nil
end
