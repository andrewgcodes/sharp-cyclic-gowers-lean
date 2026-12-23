import OrdersCatalogueSlopes

/-! Count occupied pairs in a single nonempty coarse class.
Use a tangent to the square at the global density, so that class
sizes can be arbitrary when the estimates are added. -/
noncomputable section
namespace Cyclic.Orders.Joint.Cells
open Finset
open Cube (pr)
open Cyclic.Orders.Coefficients (avg_sum_finset)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I H K : Type} [Fintype I] [Nonempty I] {δ α : ℝ}
    {P : H → I → Prop} {Q : H → H → I → Prop}

def bit (P : H → I → Prop) (x : H) (i : I) : ℝ := if P x i then 1 else 0

def pop (P : H → I → Prop) (s : Finset H) (i : I) : ℝ := ∑ x ∈ s, bit P x i

def overlap (P : H → I → Prop) (x y : H) := pr (fun i => P x i ∧ P y i)

lemma first (P : H → I → Prop) (s : Finset H) :
    (Law.unif I).avg (pop P s) = ∑ x ∈ s, pr (P x) :=
  avg_sum_finset _ _ (bit P)

lemma second (P : H → I → Prop) (s : Finset H) :
    (Law.unif I).avg (fun i => pop P s i ^ 2) =
      ∑ y ∈ s, ∑ x ∈ s, overlap P x y := by
  let f := fun y x i => bit P y i * bit P x i
  have he (y x) : (Law.unif I).avg (f y x) = overlap P x y := by
    unfold overlap pr Law.probability
    congr 1
    funext i
    by_cases hx : P x i <;> by_cases hy : P y i <;> simp [hx,hy,f,bit]
  have h (i : I) : pop P s i ^ 2 = ∑ y ∈ s, ∑ x ∈ s, f y x i := by
    simp only [pop,f,sq,sum_mul_sum]
  simp_rw [h]
  rw [avg_sum_finset _ s (fun y i => ∑ x ∈ s, f y x i)]
  apply sum_congr rfl
  intro y _
  rw [avg_sum_finset _ s (f y)]
  exact sum_congr rfl fun x _ => he y x

theorem tangent (P : H → I → Prop) (s : Finset H) (α : ℝ) :
    (s.card:ℝ) * (2*α*(∑ x ∈ s, pr (P x))) ≤
      (∑ y ∈ s, ∑ x ∈ s, overlap P x y) + ((s.card:ℝ)*α)^2 := by
  let u : ℝ := s.card*α
  have h := (Law.unif I).avg_mono (f:=fun i => (2*u)*pop P s i)
    (g:=fun i => pop P s i ^ 2 + u^2) (fun i _ => by nlinarith only [sq_nonneg (pop P s i-u)])
  rw [Law.avg_smul,first,Law.avg_add,Law.avg_const,second] at h
  unfold u at h
  convert h using 1
  ring

#print axioms tangent
end Cyclic.Orders.Joint.Cells
end
