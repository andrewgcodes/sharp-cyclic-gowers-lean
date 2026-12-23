import OrdersGowersExactFourDefs

/-! The first slot reads the full character tuple. Both step arguments
live in the original visible space, independently of the hidden length. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset
open NearFour (Vec BiAffine)
open NearFour.Exact (Congruent)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m d : ℕ}

def Represents (n : ℕ) (U : Vec d) (P : BiAffine m m) (Q : Fin d → BiAffine m m)
    (x y : Vec m) (ν : ZMod p) : Prop :=
  ∃ E : Vec d, (∀ i, |E i| ≤ (2:ℝ)^n) ∧
    (∀ i, ∃ z : ℤ, E i - (Q i).eval x y = z) ∧
    ∃ z : ℤ, (ν.val:ℝ) = P.eval x y + (∑ i, U i * E i) + (z:ℝ)*p

def rounded (U : Vec d) : Fin d → ℤ := fun j => round (U j)

def frequencies (p : ℕ) (c : Fin d → ℤ) : Fin d → ZMod p := fun j => c j

def form (i : Fin m) (c : Fin d → ℤ) (P : BiAffine m m) (Q : Fin d → BiAffine m m)
    (x y : Vec m) : (Vec m × Vec d) →ₗ[ℝ] ℝ :=
  let u := (LinearMap.proj i : Vec m →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ (Vec m) (Vec d))
  let w := fun j => (LinearMap.proj j : Vec d →ₗ[ℝ] ℝ).comp (LinearMap.snd ℝ (Vec m) (Vec d))
  P.eval x y • u + ∑ j, (Q j).eval x y • ((c j:ℝ) • u - w j)

theorem form_apply (i : Fin m) (c : Fin d → ℤ) (P : BiAffine m m)
    (Q : Fin d → BiAffine m m) (x y l : Vec m) (w : Vec d) :
    form i c P Q x y (l,w) = l i * P.eval x y +
      ∑ j, ((c j:ℝ) * l i - w j) * (Q j).eval x y := by
  simp only [form,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply,
    LinearMap.proj_apply,smul_eq_mul]
  rw [mul_comm (P.eval x y)]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => mul_comm _ _)

def Tracks (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) (B : ℝ)
    (V : (Vec m × Vec d) →ₗ[ℝ] ℝ) (ν : ZMod p) : Prop :=
  ∀ (t : ZMod p) (l : Vec m) (w : Vec d), Congruent γ t l → Congruent χ t w →
    ∃ z : ℤ, |(ν.val:ℝ)*t.val/p - V (l,w) - z| ≤ B * max ‖l‖ ‖w‖

#print axioms form_apply
end Cyclic.Orders.Relative
end
