import OrdersDriftExtract

/-! Field coefficients are applied to the arguments of the
homomorphisms. Each presentation uses only differences inside
its own support. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}
open Menu (eval cost Walk)
variable {p k d : ℕ} [Fact (Nat.Prime p)] {J : Type} [Fintype J]
  {S : J → ZMod p → Prop} {t : J → ZMod p}

def weights (v : ∀ j, Walk (S j) k (t j)) (y : J × ZMod p) := (v y.1).coeff y.2

lemma weights_cost (v : ∀ j, Walk (S j) k (t j)) (hJ : Fintype.card J ≤ 2^d) :
    cost (weights v) ≤ 2^(d+k) := by
  rw [cost,Fintype.sum_prod_type,pow_add]
  exact (sum_le_sum (s:=univ) (fun j _ => (v j).bound)).trans (by
    rw [sum_const,card_univ,smul_eq_mul];exact Nat.mul_le_mul_right _ hJ)

def pick (S : J → ZMod p → Prop) (c : J → ZMod p) (y : J × ZMod p) :=
  if S y.1 y.2 then y.2 else c y.1

omit [Fact (Nat.Prime p)] [Fintype J] in
lemma pick_mem (c : J → ZMod p) (hc : ∀ j, S j (c j)) (y : J × ZMod p) :
    S y.1 (pick S c y) := by unfold pick;split;assumption;exact hc _

lemma sum_differences {V : Type} [AddCommGroup V]
    (v : ∀ j, Walk (S j) k (t j)) (c : J → ZMod p) (g : J → ZMod p → V) :
    eval (fun y => g y.1 (pick S c y) - g y.1 (c y.1)) (weights v) =
      ∑ j, eval (g j) (v j).coeff := by
  rw [eval,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  change eval (fun z => g j (pick S c (j,z))-g j (c j)) (v j).coeff = _
  rw [Menu.eval_sub,Menu.eval_constant,Walk.zero,zero_smul,sub_zero]
  exact Menu.eval_eq _ fun z hz => by simp only [pick,if_pos ((v j).domain z hz)]

lemma sum_field (v : ∀ j, Walk (S j) k (t j)) (c z : J → ZMod p) :
    eval (fun y => (pick S c y-c y.1)*z y.1) (weights v) = ∑ j, t j*z j := by
  simp_rw [sub_mul]
  rw [sum_differences v c (fun j x => x*z j)]
  apply sum_congr rfl
  intro j _
  simpa only [eval,zsmul_eq_mul,id_eq,sum_mul,mul_assoc] using
    congrArg (fun y => y*z j) (v j).displacement

#print axioms sum_field
#print axioms sum_differences
end Cyclic.Orders.Joint.Drift
end
