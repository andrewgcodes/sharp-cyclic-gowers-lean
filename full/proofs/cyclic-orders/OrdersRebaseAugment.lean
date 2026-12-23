import OrdersRebaseCenter

/-! Append the adjusted clocks and a constant one. The
new coordinates determine the original tuple by one fixed
linear map at every input, including boundary points. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
variable {H : Type} [AddCommGroup H] {Z : H → Vec b} {F ψ : H → Vec r}


def augment (R : Fin r → Vec b) (a : Vec r) (c : Vec b) (x : Vec r) (u : Vec b) :
    Vec (r+(b+1)) :=
  Fin.append (adjusted R a c x u) (Fin.append (u-c) (fun _ : Fin 1 => (1:ℝ)))

def firstPart (r b : ℕ) : Vec (r+(b+1)) →ₗ[ℝ] Vec r :=
  LinearMap.pi fun i => LinearMap.proj (Fin.castAdd (b+1) i)

def clockPart (r b : ℕ) : Vec (r+(b+1)) →ₗ[ℝ] Vec b :=
  LinearMap.pi fun i => LinearMap.proj (Fin.natAdd r (Fin.castAdd 1 i))

def lastPart (r b : ℕ) : Vec (r+(b+1)) →ₗ[ℝ] ℝ :=
  LinearMap.proj (Fin.natAdd r (Fin.natAdd b (0:Fin 1)))

def recover (R : Fin r → Vec b) (a : Vec r) (c : Vec b) :
    Vec (r+(b+1)) →ₗ[ℝ] Vec r :=
  firstPart r b + (residual R).comp (clockPart r b) +
    (lastPart r b).smulRight (offset R a c + residual R c)

lemma first_augment : firstPart r b (augment R a c x u) = adjusted R a c x u := by
  funext i
  exact Fin.append_left _ _ _

lemma clock_augment : clockPart r b (augment R a c x u) = u-c := by
  funext i
  simp only [clockPart,LinearMap.pi_apply,LinearMap.proj_apply,augment,
    Fin.append_right,Fin.append_left]

lemma last_augment : lastPart r b (augment R a c x u) = 1 := by
  simp only [lastPart,LinearMap.proj_apply,augment,Fin.append_right]

theorem recover_augment : recover R a c (augment R a c x u) = x := by
  rw [recover,LinearMap.add_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.smulRight_apply,first_augment,clock_augment,last_augment,one_smul,map_sub,adjusted]
  abel

#print axioms first_augment
#print axioms clock_augment
#print axioms last_augment
#print axioms recover_augment

end Cyclic.Orders.Joint.Rebase
end
