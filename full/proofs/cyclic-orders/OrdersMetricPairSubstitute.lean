import OrdersMetricPairForms

/-! Translate the second argument by the frozen
column and add the new affine correction on the first
argument. The same construction works in the product
of the value cover and its residue coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open NearFour.Metric (Close)
open NearFour (Lifts)
variable {V K : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup K]
    {Y : ZMod p → Vec s} [NeZero p] {B : AxisFamily n Y} {F : ZMod p → ZMod p → G}
    {U : Control G} {T : ZMod p → Prop} {f : G →+ K} {ρ : Vec r × Vec d →+ K}
    {cover : V →+ K} {R : ℝ} {q u : ℕ}
open ScaledPair (Pair)
open Response (Point)
open Response.Refine (Chosen)
variable {π : Vec r →+ G} {g : V →+ G} {Q H : ℝ} {M D : ℕ}

section
def weight (B : AxisFamily n Y) : (Fin B.m → V) →ₗ[ℝ] Vec B.s →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun x y => form B x y)
    (by intros;simp only [form,Pi.add_apply,smul_add,sum_add_distrib])
    (by intro a x y;simp only [form,Pi.smul_apply,smul_sum]
        exact sum_congr rfl fun _ _ => smul_comm ..)
    (by intros;simp only [form,map_add,Pi.add_apply,add_smul,sum_add_distrib])
    (by intros;simp only [form,map_smul,Pi.smul_apply,smul_sum,smul_eq_mul,mul_smul])

def moved (B : AxisFamily n Y) (c : Fin B.m → V) (L : Vec m →ₗ[ℝ] (Fin B.m → V))
    (z : Vec B.s) (a : V) (T : Vec m →ₗ[ℝ] V) : BiForm V m B.s where
  const := a - weight B c z
  left := T - ((weight B).comp L).flip z
  right := weight B c
  bil := (weight B).comp L

lemma moved_eval (B : AxisFamily n Y) (c : Fin B.m → V) (L : Vec m →ₗ[ℝ] (Fin B.m → V))
    (z : Vec B.s) (a : V) (T : Vec m →ₗ[ℝ] V) (x : Vec m) (y : Vec B.s) :
    (moved B c L z a T).eval x y = form B (c+L x) (y-z) + (a+T x) := by
  change a - weight B c z + (T x - weight B (L x) z) + weight B c y +
    weight B (L x) y = weight B (c + L x) (y-z) + (a + T x)
  rw [map_add (weight B),LinearMap.add_apply,map_sub,map_sub]
  abel

#print axioms moved_eval
end

end Cyclic.Orders.Joint.MetricWord
end
