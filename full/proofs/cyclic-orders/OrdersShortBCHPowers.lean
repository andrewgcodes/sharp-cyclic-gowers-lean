import OrdersShortCenter

/-! Integer powers of two elements with central commutator. Applying
the logarithm and polynomial continuation yields a quadratic formula
for the product on every real ray. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset Module Cyclic.Sharp.Vertical
open scoped Classical commutatorElement
set_option autoImplicit false
variable {d R S : ℕ} {G : Model d} {D K W : Submodule ℚ (VecQ d)}

namespace BCH
variable {A : Type} [Group A] {a b c : A}

lemma swap (a b : A) : a*b = ⁅a,b⁆ * (b*a) := by
  rw [commutatorElement_def]
  group

lemma commute_nat (hc : ∀ w, Commute w c) (he : ⁅a,b⁆ = c) (n : ℕ) :
    a*b^n = b^n*a*c^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : a*b = b*a*c := (swap _ _).trans (by rw [he,(hc _).eq])
    rw [pow_succ,← mul_assoc,ih,mul_assoc _ (c^n) b,((hc b).pow_right n).symm.eq,
      ← mul_assoc,mul_assoc (b^n) a b,hh,pow_succ']
    simp only [mul_assoc]

theorem powers (hc : ∀ w, Commute w c) (he : ⁅a,b⁆ = c) (n : ℕ) :
    a^n*b^n = (a*b)^n * c^(n.choose 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a,pow_succ b,← mul_assoc,mul_assoc _ a (b^n),commute_nat hc he,
      ← mul_assoc,← mul_assoc,ih]
    rw [Nat.choose_succ_succ,Nat.choose_one_right,pow_add,pow_succ (a*b)]
    have h₁ := ((hc a).pow_right (n.choose 2)).symm.eq
    have h₂ := ((hc b).pow_right (n.choose 2)).symm.eq
    have h₃ := ((hc b).pow_right n).symm.eq
    simp only [mul_assoc]
    rw [← mul_assoc (c^(n.choose 2)) a,h₁,mul_assoc, h₃,
      ← mul_assoc (c^(n.choose 2)) b,h₂]
    simp only [mul_assoc,← pow_add,add_comm (n.choose 2) n]
    rw [pow_zero,one_mul]

lemma choose_two_cast (n : ℕ) : (n.choose 2 : ℝ) = (n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,ih,Nat.cast_succ]
    ring
end BCH

namespace Model
variable (G) {x y z : Vec d}
variable (h : ∀ w, G.mul w (G.exp z) = G.mul (G.exp z) w)
    (hz : G.log (G.comm (G.exp x) (G.exp y)) = z)
include h hz

lemma central_contracted_nat (n : ℕ) :
    G.contracted x y n = (n:ℝ) • G.logMul x y + ((n:ℝ)*((n:ℝ)-1)/2) • z := by
  have hc : ∀ w, Commute w (G.ofVec (G.exp z)) := fun w => h (G.ofVec.symm w)
  have he : ⁅G.ofVec (G.exp x),G.ofVec (G.exp y)⁆ = G.ofVec (G.exp z) := by
    rw [← G.comm_eq,← hz,G.exp_log]
  have hp : G.mul (G.pow (G.exp x) n) (G.pow (G.exp y) n) =
      G.mul (G.pow (G.mul (G.exp x) (G.exp y)) n) (G.pow (G.exp z) (n.choose 2)) := by
    have hh := BCH.powers hc he n
    change _ = G.ofVec (G.mul (G.exp x) (G.exp y))^n * G.ofVec (G.exp z)^(n.choose 2) at hh
    rw [← G.ofVec_pow,← G.ofVec_pow,← G.ofVec_pow,← G.ofVec_pow] at hh
    exact hh
  have hm : G.logMul ((n:ℝ) • G.logMul x y) ((n.choose 2:ℝ) • z) =
      G.logMul ((n.choose 2:ℝ) • z) ((n:ℝ) • G.logMul x y) :=
    congrArg G.log (G.central_line (h _) _)
  rw [contracted,G.exp_nat,G.exp_nat,hp,G.log_mul,G.log_pow,G.log_pow,G.log_exp,
    ← BCH.choose_two_cast]
  exact G.logMul_of_commute hm

theorem central_contracted (t : ℝ) :
    G.contracted x y t = t • G.logMul x y + (t*(t-1)/2) • z := by
  funext i
  have hd : realCurve.deg 2
      (fun s : ℝ => (s • G.logMul x y + (s*(s-1)/2) • z) i) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have h1 := realCurve.mono (by decide : 1 ≤ 2)
      (realCurve.scale (G.logMul x y i) realCurve_id)
    have h2 := realCurve.scale (z i / 2)
      (realCurve.mul realCurve_id (realCurve.sub realCurve_id (realCurve.const 1)))
    convert realCurve.add h1 h2 using 1
    funext s
    simp only [id_eq]
    ring
  exact realCurve_ext (G.contracted_degree x y i) hd
    (fun n => congrFun (G.central_contracted_nat h hz n) i) t

#print axioms central_contracted
end Model
end Cyclic.Orders.Nil
end
