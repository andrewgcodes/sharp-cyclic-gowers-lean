import OrdersFlagDefs
import OrdersRectFlagBeta

/-! Expansion over all choices of one digit per vertex. The
finite auxiliary phases remove exactly the incoherent tuples. -/
noncomputable section
namespace Cyclic.Orders.Flag.Coherence
open Gowers NearFour Finset
open Sharp (Z Grid phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p m M B r : ℕ} {I : Type} [Fintype I] [NeZero M]

abbrev Beta (M m r : ℕ) := Word r → Grid M m
abbrev Aux (M m r : ℕ) := Grid M m × Beta M m r

def realDigit (v : Z m) : Vec m := fun j => (v j : ℝ)
def alpha (θ : Grid M m) (β : Beta M m r) (w : Word r) (z : Z m) :=
  twist (r-w.card) (couple ∅ θ β w z)

lemma alpha_norm (θ : Grid M m) (β : Beta M m r) (w : Word r) (z : Z m) :
    ‖alpha θ β w z‖ = 1 := by rw [alpha,norm_twist,norm_couple]

lemma twice (n : ℕ) (x : ℂ) : twist n (twist n x) = x := by
  unfold twist
  split <;> simp

lemma twist_exp (n : ℕ) (x : ℝ) : twist n (e x) = e ((-1:ℝ)^n*x) := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · have he : n = n/2*2 := by omega
    rw [twist,if_pos h,he,pow_mul',show (-1:ℝ)^2=1 by norm_num,one_pow,one_mul]
  · have he : n = n/2*2+1 := by omega
    rw [twist,if_neg (by omega : n%2 ≠ 0),he,pow_succ,pow_mul',
      show (-1:ℝ)^2=1 by norm_num,one_pow,one_mul,neg_one_mul,e_neg]

lemma sum_exp {J : Type} [Fintype J] (f : J → ℝ) :
    e (∑ i, f i) = ∏ i, e (f i) := by
  simp only [e,Complex.ofReal_sum,mul_sum,Complex.exp_sum]

variable (U : Fin m → ZMod p) (C : Vec m → ℝ) (j : Word r → ZMod p → ℝ)
  (v : I → Z m) (ρ : ZMod p → I → ℝ)

def gauge (a : Aux M m r) (w : Word r) (x : ZMod p) :=
  (j w x:ℂ) * ∑ i, (ρ x i:ℂ) *
    (e (C (centered U x + realDigit (v i))) * alpha a.1 a.2 w (v i))

def amount (h : X p r) (x : ZMod p) (σ : Word r → I) :=
  ∏ w, j w (vertex h x w) * ρ (vertex h x w) (σ w)

def exponent (h : X p r) (x : ZMod p) (σ : Word r → I) :=
  ∑ w : Word r, (-1:ℝ)^(r-w.card) *
    C (centered U (vertex h x w) + realDigit (v (σ w)))

def mass (D : Word r → Z m) (h : X p r) (x : ZMod p) (σ : Word r → I) :=
  if coherent ∅ (v ∘ σ) D then amount j ρ h x σ else 0

lemma expansion (θ : Grid M m) (β : Beta M m r) (h : X p r) (x : ZMod p) :
    corner (gauge U C j v ρ (θ,β)) h x =
      ∑ σ : Word r → I, (amount j ρ h x σ : ℂ) * e (exponent U C v h x σ) *
        ∏ w, couple ∅ θ β w (v (σ w)) := by
  simp only [corner,gauge,mul_sum,twist_sum,twist_mul,twist_real,alpha,twice,twist_exp,
      Fintype.prod_sum]
  apply sum_congr rfl
  intro σ _
  simp only [amount,exponent,Complex.ofReal_prod,Complex.ofReal_mul,sum_exp,
    prod_mul_distrib]
  ring

lemma expand_mean (θ : Grid M m) (D : Word r → Z m)
    (hv : ∀ i k, (v i k).natAbs ≤ B) (hD : ∀ w i, (D w i).natAbs ≤ B) (hM : 4*B < M)
    (h : X p r) (x : ZMod p) :
    (𝔼 β : Beta M m r, weight D β * corner (gauge U C j v ρ (θ,β)) h x) =
      ∑ σ : Word r → I, (mass j v ρ D h x σ:ℂ) * e (exponent U C v h x σ) *
        phase (v (σ ∅)) θ := by
  simp only [expansion,mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have he := orthogonal ∅ θ (v ∘ σ) D (fun _ => hv _) hD hM
  rw [show (fun β : Beta M m r => weight D β *
          (↑(amount j ρ h x σ) * e (exponent U C v h x σ) *
            ∏ w, couple ∅ θ β w (v (σ w)))) =
      fun β => (↑(amount j ρ h x σ) * e (exponent U C v h x σ)) *
        (weight D β * ∏ w, couple ∅ θ β w ((v ∘ σ) w)) by
    funext β; simp only [Function.comp_apply];ring]
  rw [← mul_expect,he,mass]
  split <;> simp

#print axioms expand_mean
end Cyclic.Orders.Flag.Coherence
end
