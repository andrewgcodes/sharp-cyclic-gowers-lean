import OrdersTallAxisStep
import OrdersOrderedExactFourResolve

/-! Treat the full box of formal tests as a single
linear map, retaining the original line rank. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open NearFour.Exact.Axis
open NearFour
variable [Scale]
open NearFour.Exact.BothAxes (lifts_le rank_map rank_difference rank_coord firstCost rev rev_pr turn turn_eval stage residual plus eval_plus pass)
variable {p r s d t A C E r₁ s₁ r₂ s₂ m n : ℕ} {I : Type}


abbrev Test (t d : ℕ) := Fin d → Fin (2^(t^wordExp))

def weight (i : Test t d) (j : Fin d) : ℝ := (i j).val

def combine (t d : ℕ) : Vec d →ₗ[ℝ] (Test t d → ℝ) :=
  LinearMap.pi fun i => ∑ j, weight i j • (LinearMap.proj j : Vec d →ₗ[ℝ] ℝ)

theorem combine_apply (u : Vec d) (i : Test t d) :
    combine t d u i = ∑ j, weight i j * u j := by
  simp only [combine,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]

def forms (Q : Fin d → BiAffine r s) (i : Test t d) : BiAffine r s where
  const := ∑ j, weight i j * (Q j).const
  left := ∑ j, weight i j • (Q j).left
  right := ∑ j, weight i j • (Q j).right
  bil := ∑ j, weight i j • (Q j).bil

theorem forms_apply (Q : Fin d → BiAffine r s) (i : Test t d) (x : Vec r) (y : Vec s) :
    (forms Q i).eval x y = ∑ j, weight i j * (Q j).eval x y := by
  simp only [BiAffine.eval,forms,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,mul_add,sum_add_distrib]

theorem combine_bound {u : Vec d} (hd : d ≤ A*t^wordExp)
    (hu : ∀ j, |u j| ≤ (2:ℝ)^(A*t^wordExp)) (i : Test t d) :
    |combine t d u i| ≤ (2:ℝ)^(firstCost A*t^wordExp) := by
  have hd' : (d:ℝ) ≤ 2^(A*t^wordExp) := by exact_mod_cast hd.trans Nat.lt_two_pow_self.le
  rw [combine_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun _ => (2:ℝ)^(t^wordExp)*2^(A*t^wordExp)) ?_).trans ?_
  · intro j _
    have hw : |weight i j| ≤ 2^(t^wordExp) := by
      rw [weight,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (i j).isLt.le
    rw [abs_mul]
    exact mul_le_mul hw (hu j) (abs_nonneg _) (by positivity)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (2:ℝ)^(t^wordExp)*2^(A*t^wordExp))).trans
  rw [← pow_add,← pow_add,show A*t^wordExp+(t^wordExp+A*t^wordExp)=firstCost A*t^wordExp by unfold firstCost;ring]

def applyTests (t : ℕ) (f : ZMod p → ZMod p → Vec d) (a x : ZMod p) :=
  combine t d (f a x)

variable [NeZero p] {D : Domain p} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Q : Fin d → BiAffine r s} {f : ZMod p → ZMod p → Vec d}

theorem first (h : Normal A t D Z Y Q f) :
    AxisInput (firstCost A) t D Z Y (forms Q) (applyTests t f) := by
  have he := Nat.mul_le_mul_right (t^labelExp) (show A ≤ firstCost A by unfold firstCost;omega)
  refine ⟨(eps_le he).trans h.density,lifts_le h.left he,lifts_le h.right he,h.freimanZ,
    fun a => rank_map (h.rows a) he (combine t d),?_,?_⟩
  · exact fun a x hx i => combine_bound h.size (h.bound a x hx) i
  intro a x hx i
  choose k hk using h.congr a x hx
  refine ⟨∑ j, ((i j).val:ℤ)*k j,?_⟩
  simp only [value,applyTests,combine_apply,forms_apply,← sum_sub_distrib,
    Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  exact sum_congr rfl (fun j _ => by rw [← mul_sub,hk];rfl)

#print axioms combine_bound
#print axioms first

end Cyclic.Orders.Joint.Tall
end
