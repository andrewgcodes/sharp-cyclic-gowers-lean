import OrdersCoupledRecover

/-! For each point attach the two real coordinates by
dividing by its own denominator. A multiple of the denominator
gives an exact identity in the original group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}
variable {d : ℕ} {w : G → Vec m × Vec r} {x : G} {v : Vec m × Vec r}


def Represents (π : Vec r →+ G) (u : Fin m → G) (K : ℕ) (H : ℝ) (x : G) :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ K ∧ ∃ z : Z m, (∀ i, (z i).natAbs ≤ K) ∧
    Close π H (d • x - read u z)

def Legal (π : Vec r →+ G) (u : Fin m → G) (K : ℕ) (H : ℝ) (x : G) (v : Vec m × Vec r) :=
  ‖v.1‖ ≤ K ∧ ‖v.2‖ ≤ H ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ K ∧
    ∃ (z : Z m) (y : Vec r), d • x = read u z + π y ∧ d • v = (realZ z,y)

theorem Represents.lift (h : Represents π u K H x) : ∃ v, Legal π u K H x v := by
  obtain ⟨d,hd,hd',z,hz,y,hy,he⟩ := h
  have hr : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hr' : (d:ℝ) ≠ 0 := by linarith
  refine ⟨(d:ℝ)⁻¹ • (realZ z,y),?_,?_,d,hd,hd',z,y,by rw [he];abel,?_⟩
  · change ‖(d:ℝ)⁻¹ • realZ z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)).trans
      (realZ_bound hz)
  · change ‖(d:ℝ)⁻¹ • y‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)).trans hy
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hr']

lemma Legal.multiple (h : Legal π u K H x v) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ K ∧ ∀ D : ℕ, d ∣ D →
      ∃ (z : Z m) (y : Vec r), D • x = read u z + π y ∧ D • v = (realZ z,y) := by
  obtain ⟨d,hd,hd',z,y,hx,hz⟩ := h.2.2
  refine ⟨d,hd,hd',?_⟩
  rintro D ⟨t,rfl⟩
  refine ⟨t • z,t • y,?_,?_⟩
  · rw [map_nsmul,map_nsmul,mul_comm,mul_smul,hx,smul_add]
  rw [map_nsmul,mul_comm,mul_smul,hz]
  rfl

#print axioms Represents.lift
#print axioms Legal.multiple

end Cyclic.Orders.Joint.Coupled
end
