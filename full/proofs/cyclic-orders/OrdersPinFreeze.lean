import OrdersPinExterior

/-! Freeze the second point only after taking expectations over
all reports and all step tuples. Both endpoints of the comparison
use the same report. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

open Gowers
open Cyclic.Orders.Flag (avg X)
variable {p r : ℕ} [NeZero p]

def test (K : X p r → ZMod p → ZMod p → ℂ) (b : ZMod p) (u : X p (r+1)) :=
  K (Fin.tail u) (b + u 0) b

lemma rearrange (K : X p r → ZMod p → ZMod p → ℂ) (f : ZMod p → ℂ) :
    (𝔼 h, 𝔼 a, 𝔼 b, avg f (Fin.cons (a-b) h : X p (r+1)) * K h a b) =
    𝔼 b, 𝔼 u, avg f u * test K b u := by
  conv_lhs =>
    arg 2; ext h
    rw [expect_comm]
  rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  conv_rhs => rw [expect_cons,expect_comm]
  refine expect_congr rfl fun h _ => ?_
  rw [← expect_translate b (fun a => avg f (Fin.cons (a-b) h : X p (r+1)) * K h a b)]
  simp only [test,Fin.tail_cons,Fin.cons_zero,add_sub_cancel_left]

theorem freeze {K : X p r → ZMod p → ZMod p → ℂ} {f : ZMod p → ℂ} {η : ℝ}
    (h : η ≤ 𝔼 h, (𝔼 a, 𝔼 b, avg f (Fin.cons (a-b) h : X p (r+1)) * K h a b).re) :
    ∃ b, η ≤ ‖𝔼 u, avg f u * test K b u‖ := by
  rw [← Complex.re_expect,rearrange,Complex.re_expect] at h
  obtain ⟨b,_,hb⟩ := exists_le_of_le_expect univ_nonempty h
  exact ⟨b,hb.trans (Complex.re_le_norm _)⟩

end Cyclic.Orders.Joint.Pin
end
