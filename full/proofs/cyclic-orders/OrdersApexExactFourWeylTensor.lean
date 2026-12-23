import OrdersApexExactFourWeylDefs

/-! A finite tensor identity. With the uncentered Fourier convention,
the change of variable r = x+y+t+v gives an explicit average of
rank-one kernels. No division by two is needed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Weyl
open Finset Gowers
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (l : ZMod p → ZMod p) (α : ZMod p)

def row (t x : ZMod p) := conj (f (x+t)) * conj (chi (l t+α) x)

def twist (t v : ZMod p) := chi (l t) v * conj (chi t (l v))

def factor (t : ZMod p) (z : ZMod p × ZMod p) :=
  conj (chi (l t) (z.2-t)) * conj (f (z.1+t)) * f (z.2-(z.1+t))

theorem row_hat (t : ZMod p) :
    hat (delta t f) (l t + α) = 𝔼 x, row f l α t x * f x := by
  apply expect_congr rfl
  intro x _
  unfold delta row
  ring

lemma factor_bound (hf : ∀ x, ‖f x‖ ≤ 1) (t z) : ‖factor f l t z‖ ≤ 1 := by
  rw [factor,norm_mul,norm_mul,Complex.norm_conj,norm_chi,one_mul,Complex.norm_conj]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

lemma phase (t v x y : ZMod p) :
    (conj (chi (l t+α) x) * chi (l v+α) x) * (conj (chi (l t+α) y) * chi (l v+α) y) =
    twist l t v * (conj (chi (l t) (x+t+v+y-t)) * chi (l v) (x+t+v+y-v)) := by
  simp only [twist,chi,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma tensor_entry (t v x y : ZMod p) :
    (row f l α t x * conj (row f l α v x)) * (row f l α t y * conj (row f l α v y)) =
      twist l t v * (factor f l t (x,x+t+v+y) * conj (factor f l v (x,x+t+v+y))) := by
  simp only [row,factor,map_mul,starRingEnd_self_apply,
    show x+t+v+y-(x+t)=y+v by abel,show x+t+v+y-(x+v)=y+t by abel]
  linear_combination
    conj (f (x+t)) * f (x+v) * conj (f (y+t)) * f (y+v) * phase l α t v x y

theorem tensor (t v : ZMod p) :
    (𝔼 x, row f l α t x * conj (row f l α v x))^2 =
      twist l t v * 𝔼 z, factor f l t z * conj (factor f l v z) := by
  rw [sq,expect_mul,expect_prod,mul_expect]
  apply expect_congr rfl
  intro x _
  rw [← expect_translate (x+t+v) (fun r =>
    factor f l t (x,r) * conj (factor f l v (x,r))),mul_expect,mul_expect]
  exact expect_congr rfl (fun y _ => tensor_entry f l α t v x y)

lemma twist_diff (t s v : ZMod p) :
    twist l t v * conj (twist l s v) =
      chi (l t-l s) v * conj (chi (t-s) (l v)) := by
  simp only [twist,chi,← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

#print axioms tensor_entry
#print axioms tensor
#print axioms twist_diff
end Cyclic.Orders.NearFour.Exact.Weyl
end
