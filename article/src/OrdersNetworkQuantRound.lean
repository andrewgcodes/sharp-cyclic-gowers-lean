import OrdersNetworkQuantClock
import OrdersNetworkQuantPhase

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open Cyclic.Gowers (e e_int)

def grading : Grading (Vec d) where
  deg := Form G
  const := .const
  mono := .mono
  add := .add
  mul := Form.mul

lemma inv_form {k F} (hF : Form G k F) : Form G k (fun x => F (G.inv x)) := by
  have hi (i) : Form G (G.w i) (fun x => G.inv x i) :=
    PolynomialOps.inv (grading G) (G:=G) (p:=id) (Form.variable_at G) i
  induction hF with
  | const => exact .const _
  | add _ _ ih ig => exact ih.add ig
  | var i _ ih => exact (hi i).mul ih
  | mono hl _ ih => exact ih.mono hl

lemma join_form {k F} (hF : Form G k F) : Form (clock G) k (fun x => F (tail x)) := by
  induction hF with
  | const => exact .const _
  | add _ _ ih ig => exact ih.add ig
  | var i _ ih =>
    have h : (clock G).w i.succ = G.w i := by simp [clock,clockWeight]
    rw [← h]
    exact ih.var i.succ
  | mono hl _ ih => exact ih.mono hl

/-- The integral coboundary can be arbitrarily large. Only the residual
coefficients are needed in the comparison of two phases. -/
theorem rounding (p : ℕ) {F} (hF : Form G G.step F) :
    ∃ J E : Coeff (clock G), Whole (clock G) J ∧ (∀ a, |E a| ≤ 1) ∧
      ∀ x, read (clock G) (E+J) ((clock G).inv x) = p * x 0 * F (tail x) := by
  have h : Form (clock G) (clock G).step (fun x => p * x 0 * F (tail x)) := by
    have hm := ((Form.variable_at (clock G) 0).scale p).mul (join_form G hF)
    have hzero : (clock G).w 0 = 1 := rfl
    rw [hzero,Nat.add_comm 1 G.step] at hm
    exact hm
  obtain ⟨c,hc,_⟩ := expansion (inv_form _ h) le_rfl
  let J : Coeff (clock G) := fun a => (⌊c a⌋:ℝ)
  refine ⟨J,c-J,fun a => ⟨_,rfl⟩,?_,?_⟩
  · intro a
    change |c a - ↑⌊c a⌋| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
  · intro x
    rw [sub_add_cancel,read,← hc]
    simp only [(clock G).inv_inv]

variable {p : ℕ} [NeZero p]

def tick (y : ZMod p) : ℝ := y.val / (p:ℝ)

lemma tick_le (y : ZMod p) : |tick y| ≤ 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  rw [tick,abs_of_nonneg (by positivity),div_le_iff₀ hp,one_mul]
  exact_mod_cast y.val_lt.le

lemma evaluate {q b t : ℝ} (y : ZMod p) (hq : ∃ n : ℤ, (p:ℝ)*q=n)
    (hb : ∃ m : ℤ, q-b=m) (ht : ∃ l : ℤ, -t + tick y = l) :
    e ((p:ℝ)*t*b) = e (q*y.val) := by
  obtain ⟨n,hn⟩ := hq
  obtain ⟨m,hm⟩ := hb
  obtain ⟨l,hl⟩ := ht
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have he : (p:ℝ)*t*b = q*y.val + ((-m*(y.val:ℤ)-l*(n-p*m):ℤ):ℝ) := by
    push_cast
    rw [← hn,← hm,← hl,tick]
    field_simp
    ring
  rw [he,e_int]

lemma tick_affine (n : ℤ) (y : ZMod p) (hy : (n : ZMod p) = y) :
    ∃ l : ℤ, -((n:ℝ)/p) + tick y = l := by
  obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub n y.val p).mp (by simpa using hy)
  have hr : (y.val:ℝ)-n=(p:ℝ)*l := by exact_mod_cast hl
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  refine ⟨l,?_⟩
  rw [tick,← neg_div,← add_div,neg_add_eq_sub,hr,mul_div_cancel_left₀ _ hp]

lemma polynomial {H : Type} [AddCommGroup H] (t : H →+ ZMod p)
    {g : H → Vec d} (hg : G.Polynomial g) :
    (clock G).Polynomial (fun x => join (tick (t x)) (g x)) := by
  intro a x h
  obtain ⟨c,hc,he⟩ := hg a x h
  let n := fun w => affine ((t x).val : ℤ) (fun i => ((t (h i)).val:ℤ)) w
  have hn : BoolPoly 1 (fun w => (n w:ℝ)/p) := by
    simp only [div_eq_inv_mul]
    exact (Coord.BoolPoly.grading a).scale (p:ℝ)⁻¹
      (Coord.BoolPoly.affine_poly ((t x).val : ℤ) (fun i => ((t (h i)).val:ℤ)))
  refine ⟨fun w => join ((n w:ℝ)/p) (c w),((clock G).cube_iff _).mpr ?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp only [join_zero,show (clock G).w 0 = 1 from rfl]; exact hn
    | succ j =>
      have hj : (clock G).w j.succ = G.w j := by simp [clock,clockWeight]
      simp only [join_succ,hj]
      exact hc.boolPoly j
  · intro w
    simp only [clock_equiv,tail_join,join_zero]
    exact ⟨tick_affine _ _ (by simp [n,affine,map_sum]),he w⟩

#print axioms rounding
#print axioms evaluate
#print axioms polynomial

end Cyclic.Orders.Nil.Quant
end
