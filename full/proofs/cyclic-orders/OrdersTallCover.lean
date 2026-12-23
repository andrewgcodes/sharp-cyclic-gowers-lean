import OrdersTallRechart
import OrdersReturnExactFour

/-! Keep a joint cell estimate using the smaller
row rank exponent. The cost of the auxiliary restriction is
the product of label and test budgets. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open NearFour.Exact.RowProof
variable [Scale] {p r t A : ℕ} {I : Type} [Fintype I]


def RowCover : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {p r : ℕ} [Fact (Nat.Prime p)] {I : Type} [Fintype I]
    (Y : ZMod p → Vec r) (χ : Fin r → ZMod p), Lifts (A*t^labelExp) Y →
    (∀ i x, ∃ m : ℤ, Y x i = ((χ i*x).val:ℝ)/p + m) →
    ∀ (E : ZMod p → Prop) (P : Finset I) (f : ZMod p → I → ℝ)
      (a : I → ℝ) (v : I → Vec r), eps (A*t^labelExp) ≤ pr E →
    (∀ x, E x → ∀ i, |f x i| ≤ (2:ℝ)^(A*t^wordExp)) →
    (∃ d ≤ A*t^labelExp, ∃ U : Vec d →ₗ[ℝ] (I → ℝ), ∃ c : I → ℝ,
      ∀ x, E x → ∃ z, f x = c + U z) →
    (∀ x, E x → ∀ i, ∃ m : ℤ, f x i - (a i + ∑ j, v i j*Y x j) = (m:ℝ)) →
    HalvingCover (sums (2^(t^wordExp)) (deltas (fun i => slopeMk χ (v i)) P)) (slopeCell χ 2) (C*t^entropyExp)

def precisionAt (A t : ℕ) := (A+8)*t^wordExp

lemma joint_loss (A : ℕ) (ht : 2 ≤ t) :
    A*t^labelExp + 3*(A*t^labelExp)*(A*t^wordExp + precisionAt A t + 2) +
      3*(A*t^labelExp)*(A*t^wordExp + precisionAt A t + 2) ≤ loss A * t^entropyExp := by
  have h₁ := Nat.pow_le_pow_right (by omega : 0 < t) (Nat.le_add_right labelExp wordExp)
  have h₂ : 2 ≤ 2*t^wordExp := Nat.le_mul_of_pos_right _ (by positivity)
  unfold precisionAt loss
  calc
    _ ≤ A*t^entropyExp + 3*(A*t^labelExp)*(A*t^wordExp + (A+8)*t^wordExp + 2*t^wordExp) +
        3*(A*t^labelExp)*(A*t^wordExp + (A+8)*t^wordExp + 2*t^wordExp) := by gcongr
    _ = _ := by rw [show t^entropyExp = t^labelExp*t^wordExp from pow_add ..]; ring

lemma common_cell [NeZero p] (ht : 2 ≤ t) (Y : ZMod p → Vec r)
    (hY : Lifts (A*t^labelExp) Y) (E : ZMod p → Prop) (f : ZMod p → I → ℝ)
    (hp : eps (A*t^labelExp) ≤ pr E) (hb : ∀ x, E x → ∀ i, |f x i| ≤ (2:ℝ)^(A*t^wordExp))
    (hf : ∃ d ≤ A*t^labelExp, ∃ U : Vec d →ₗ[ℝ] (I → ℝ), ∃ c : I → ℝ, ∀ x, E x → ∃ z, f x = c + U z) :
    ∃ S : ZMod p → Prop, (∀ x, S x → E x) ∧ eps (loss A*t^entropyExp) ≤ pr S ∧
      (∀ x, S x → ∀ y, S y → ∀ i, |f x i - f y i| ≤ eps (precisionAt A t)) ∧
      ∀ x, S x → ∀ y, S y → ∀ i, |Y x i - Y y i| ≤ eps (precisionAt A t) := by
  obtain ⟨T,hT,hp',ht'⟩ := affine_cell f E hp hb hf (precisionAt A t)
  have hd : A*t^labelExp ≤ A*t^wordExp :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  obtain ⟨S,hS,hp'',hs⟩ := affine_cell Y T hp'
    (m := A*t^wordExp) (fun x _ i => (hY.bound x i).trans (pow_le_pow_right₀ (by norm_num) hd))
    ⟨r,hY.size,LinearMap.id,0,fun x _ => ⟨Y x,by simp⟩⟩ (precisionAt A t)
  exact ⟨S,fun x hx => hT _ (hS x hx),(eps_le (joint_loss A ht)).trans hp'',
    fun x hx y hy => ht' _ (hS x hx) _ (hS y hy),hs⟩

lemma precision_cost {r A t : ℕ} (hA : 1 ≤ A) (ht : 2 ≤ t) (hr : r ≤ A*t^labelExp) :
    8 * (((2^(t^wordExp):ℕ):ℝ) * (eps (precisionAt A t) + eps (precisionAt A t)) +
      (r:ℝ)*eps (precisionAt A t)) ≤ 1/2 := by
  have h₀ : A*t^labelExp ≤ A*t^wordExp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have h₁ : (r:ℝ) ≤ 2^(A*t^wordExp) := by
    exact_mod_cast ((hr.trans h₀).trans Nat.lt_two_pow_self.le)
  have h₂ : ((2^(t^wordExp):ℕ):ℝ) ≤ 2^(A*t^wordExp) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_left (t^wordExp) hA)
  have h₃ : (2:ℝ)^(A*t^wordExp) * 2^6 ≤ 2^(precisionAt A t) := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have hx : 0 < t^wordExp := by positivity
    rw [precisionAt,add_mul]; omega
  unfold eps
  rw [← two_mul,← mul_assoc _ (2:ℝ) (1 / _),← add_mul,← mul_assoc,mul_one_div,div_le_div_iff₀
    (by positivity) (by norm_num)]
  linarith only [h₁,h₂,h₃]

theorem row_cover : RowCover := by
  intro A hA
  refine ⟨2*(loss A+1),by omega,?_⟩
  intro t ht p r _ I _ Y χ hY hχ E P f a v hp hb hf he
  obtain ⟨S,hS,hs,hf',hy⟩ := common_cell ht Y hY E f hp hb hf
  have hv (i) : Flat Y S (eps (precisionAt A t)) (v i) :=
    flat_coord (a := a i) (f := fun x => f x i) (fun x hx => he x (hS x hx) i)
      (fun x hx y hy => hf' x hx y hy i)
  have hc : HalvingCover (sums (2^(t^wordExp)) (deltas (fun i => slopeMk χ (v i)) P))
      (slopeCell χ 2) (2*(loss A*t^entropyExp+1)) := by
    apply RowProof.covered S (loss A*t^entropyExp)
    intro u hu
    obtain ⟨z,hz,hflat⟩ := flat_sum v hv P _ _ hu
    exact ⟨z,hz,peak_of_close hs _ ((hflat.floor hy).close hχ (precision_cost hA ht hY.size))⟩
  obtain ⟨U,hU,h⟩ := hc
  refine ⟨U,hU.trans (Nat.pow_le_pow_right (by decide) ?_),h⟩
  rw [mul_assoc,add_mul,one_mul]
  have hpos : 0 < t^entropyExp := by positivity
  omega

#print axioms common_cell
#print axioms row_cover

end Cyclic.Orders.Joint.Tall
end
