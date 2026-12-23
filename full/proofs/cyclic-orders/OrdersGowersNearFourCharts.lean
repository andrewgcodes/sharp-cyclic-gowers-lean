import OrdersGowersNearFourCapture
import OrdersGowersNearFourCanonical

/-! Freeze one half-interval per character. A lift of a short displacement
between two points in the same chart equals their actual difference. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Priority
open Finset Sharp Gowers
open Cube (pr)
open scoped Classical
set_option autoImplicit false
variable {n p r d b : ℕ} [NeZero p]
  {x y : ZMod p} {Y : ZMod p → Vec r} {β : Fin r → ZMod p} {γ : Fin d → ZMod p}

def cuts (β : Fin r → ZMod p) (x : ZMod p) : Fin r → Bool :=
  fun i => decide (canonical β x i ≤ 1/2)

theorem freeze (β : Fin r → ZMod p) (γ : Fin d → ZMod p) {S : Finset (ZMod p)}
    (h : eps n ≤ pr (· ∈ S)) :
    ∃ E : Finset (ZMod p), eps (n+(r+d)) ≤ pr (· ∈ E) ∧ E ⊆ S ∧
      ∀ x ∈ E, ∀ y ∈ E, cuts β x = cuts β y ∧ cuts γ x = cuts γ y := by
  let e : (Fin r → Bool) × (Fin d → Bool) ≃ Fin (2^(r+d)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod,pow_add])
  let f := fun x => e (cuts β x,cuts γ x)
  obtain ⟨a,ha⟩ := Ordered.freeze_tag (j := r+d) f h
  let E := S.filter fun x => f x = a
  refine ⟨E,?_,filter_subset ..,?_⟩
  · exact ha.trans (Cube.pr_mono (fun _ hx => mem_filter.mpr ⟨hx.2,hx.1⟩))
  intro x hx y hy
  exact Prod.mk.inj (e.injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))

lemma cut_bound (h : cuts β x = cuts β y) (i : Fin r) :
    |canonical β x i - canonical β y i| ≤ 1/2 := by
  have hx := canonical_range β x i
  have hy := canonical_range β y i
  have h' : canonical β x i ≤ 1/2 ↔ canonical β y i ≤ 1/2 := by
    simpa only [cuts,decide_eq_decide] using congrFun h i
  rw [abs_le]
  by_cases hv : canonical β x i ≤ 1/2
  · have := h'.mp hv
    constructor <;> linarith
  have := mt h'.mpr hv
  constructor <;> linarith

lemma exact_lift (h : cuts β x = cuts β y) (i : Fin r)
    {v : ℝ} (hv : ‖v‖ ≤ 1/4)
    (hz : ∃ m : ℤ, canonical β (x-y) i - v = m) :
    canonical β x i - canonical β y i = v := by
  obtain ⟨m,hm⟩ := hz
  have hc := carry β (x-y) y i
  rw [sub_add_cancel] at hc
  have hi : ∃ j : ℤ, canonical β x i - canonical β y i - v = j := by
    rcases hc with hc|hc
    · exact ⟨m,by linarith⟩
    exact ⟨m-1,by push_cast; linarith⟩
  obtain ⟨j,hj⟩ := hi
  have h₁ := abs_le.mp (cut_bound h i)
  rw [Real.norm_eq_abs,abs_le] at hv
  have hj₁ : (-1:ℤ) < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
  have hj₂ : j < (1:ℤ) := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
  rw [show j = 0 by omega,Int.cast_zero] at hj
  exact sub_eq_zero.mp hj

lemma chi_repr (a x : ZMod p) : chi a x = e (((a*x).val:ℝ)/p) := by
  rw [chi,show a*x = (((a*x).val:ℕ):ZMod p) from (ZMod.natCast_zmod_val _).symm,
    ZMod.stdAddChar_apply,ZMod.toCircle_natCast,e,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_natCast,mul_div_assoc,ZMod.natCast_zmod_val]

lemma close_char (a : ZMod p) {v : ℝ} (h : ∃ z : ℤ, ((a*(x-y)).val:ℝ)/p - v = z)
    (hv : ‖v‖ ≤ eps n) (hn : 2*b+5 ≤ n) :
    ‖chi a x - chi a y‖ ≤ eps (2*b+2) := by
  obtain ⟨z,hz⟩ := h
  have he : chi a (x-y) = e v := by
    rw [chi_repr,sub_eq_iff_eq_add'.mp hz,e_int]
  have hs := chi_add a (x-y) y
  rw [sub_add_cancel,he] at hs
  rw [hs,← sub_one_mul,norm_mul,norm_chi,mul_one]
  refine (Control.Period.phase_step _).trans
    ((mul_le_mul_of_nonneg_left (hv.trans (eps_le hn)) (by positivity)).trans_eq ?_)
  rw [show 2*b+5 = 2*b+2+3 from rfl,eps,eps,pow_add]
  field_simp

#print axioms freeze
#print axioms exact_lift
#print axioms close_char
end Cyclic.Orders.NearFour.Priority
end
