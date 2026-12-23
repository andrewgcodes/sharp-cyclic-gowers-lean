import OrdersPolarLower

/-! Isolate the only nonordinary entries of the
mixed array. The same visible coordinate multiplies the
angle, its integer part, and the selected integer rows. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open Response (Point MeasuredGraph toSteps)
open Response.TripleSlope (entry companion)
open Response.Refine (left right)
open NearFour (Freiman)
open NearFour.Exact (Tri Extends)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t d : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (Z : ZMod p → Vec d)
open NearFour.Slope (Y)
open Response (Sheet SlopeRow contractLin)
open NearFour.Exact.KernelGrid (cast)
variable (W : Submodule ℝ (Point (ZMod p) → ℝ))


def productEntry (i : Fin 3) (j : Fin G.S.d) (u : ZMod p → ZMod p → ℝ)
    (x : Point (ZMod p)) := G.S.X (entry i x) j * u (companion i x).1 (companion i x).2

structure Contains : Prop where
  visible : plain G Z ≤ W
  angles : ∀ i j a, productEntry G i j (fun x y => (G.H i).C.θ x y a) ∈ W
  floors : ∀ i j a, productEntry G i j (fun x y => ((G.H i).C.w x y a:ℝ)) ∈ W
  words : ∀ i j a, productEntry G i j (fun x y => ((G.H i).C.z x y a:ℝ)) ∈ W

omit [Fact (Nat.Prime p)] [Tall.Scale] in
lemma linear_member (g : Point (ZMod p) → Vec l) (M : Vec l →ₗ[ℝ] ℝ)
    (hg : ∀ j, (fun x => g x j) ∈ W) : (fun x => M (g x)) ∈ W := by
  obtain ⟨u,hu⟩ := Fraction.dot_of_linear M
  have he : (fun x => M (g x)) = ∑ j, u j • (fun x => g x j) := by
    funext x
    rw [← hu,NearFour.Exact.Periods.dot_apply,Finset.sum_apply]
    rfl
  rw [he]
  exact W.sum_mem fun j _ => W.smul_mem _ (hg j)

lemma product_member (i : Fin 3) (j : Fin G.S.d) (v : ZMod p → ZMod p → Vec l)
    (M : Vec l →ₗ[ℝ] Vec m) (k : Fin m)
    (hv : ∀ a, productEntry G i j (fun x y => v x y a) ∈ W) :
    productEntry G i j (fun x y => M (v x y) k) ∈ W := by
  let g := fun x => G.S.X (entry i x) j • v (companion i x).1 (companion i x).2
  have he : productEntry G i j (fun x y => M (v x y) k) =
      fun x => ((LinearMap.proj k).comp M) (g x) := by
    funext x
    simp only [productEntry,g,LinearMap.comp_apply,LinearMap.proj_apply,map_smul,
      smul_eq_mul]
  rw [he]
  exact linear_member W g _ hv

#print axioms linear_member
#print axioms product_member

end Cyclic.Orders.Joint.Polarize
end
