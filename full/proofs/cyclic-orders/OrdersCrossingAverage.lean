import OrdersCrossingSubprobability

/-! Average the squared form over the auxiliary
coordinates before estimating its expansion. The resulting
bound retains their full Gram coefficient. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open NearFour.Exact.Weyl (exchange expand_weighted form gram_square orient orient_norm orient_mul)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {T X : Type} [Fintype T] [Fintype X]
  {w : T → ℝ} {a : T → ℂ} (K : T → T → ℂ)


def gramEntry (F : T → X → ℂ) (i j : T) := 𝔼 x, F i x * conj (F j x)

def kernelEntry (w : T → ℝ) (i j : T) :=
  𝔼 v, (w v:ℂ) * K i v * conj (K j v)

def modulate (a : T → ℂ) (F : T → X → ℂ) (x : X) (i : T) := a i * F i x

lemma expand_average (w : T → ℝ) (a : T → ℂ) (F : T → X → ℂ) :
    (↑(𝔼 x, 𝔼 v, w v * ‖𝔼 i, modulate a F x i * K i v‖^2) : ℂ) =
      𝔼 i, 𝔼 j, a i * conj (a j) * gramEntry F i j * kernelEntry K w i j := by
  rw [Complex.ofReal_expect]
  simp_rw [expand_weighted K]
  rw [exchange]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  conv_rhs => rw [gramEntry,mul_expect,expect_mul]
  refine expect_congr rfl fun x _ => ?_
  rw [modulate,modulate,map_mul,kernelEntry]
  ring

lemma expand_form (a : T → ℂ) (F : T → X → ℂ) :
    (𝔼 i, 𝔼 j, a i * conj (a j) * (K i j * gramEntry F i j)) =
      𝔼 x, form (modulate a F x) K := by
  unfold form modulate gramEntry
  rw [exchange]
  simp only [mul_expect]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  rw [map_mul]
  ring

#print axioms expand_average
#print axioms expand_form

end Cyclic.Orders.Joint.Crossing
end
