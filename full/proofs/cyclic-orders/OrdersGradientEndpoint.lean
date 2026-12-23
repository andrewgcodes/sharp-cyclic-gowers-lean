import OrdersGradientBases

/-! A five-pair comparison returns to the two actual endpoints.
Only four successful evaluations of the fitted slope are used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gradient
open Finset Rectify
open Cube (pr)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]

def Join (π : E →+ G) (B : ℕ) (S : ℝ) (D : X → G) (a : ℕ) (k l : X) (g : G)
    (u w : X) :=
  Admissible π B S (g - (a • inc D k u + inc D l w))

def total (B M : ℕ) := B*((M*M)*(M*M))

def cost (B M a : ℕ) (S R : ℝ) :=
  (((M*M)*(M*M):ℕ):ℝ)*S +
    B*(((M*M:ℕ):ℝ)*(a*twice M R)+((M*M:ℕ):ℝ)*twice M R)

omit [NormedSpace ℝ E] in
theorem compare_one (D : X → G) (A : X →+ G) (k u : X)
    (h₁ : Admissible π M R (D (k+u)-A (k+u))) (h₂ : Admissible π M R (D u-A u)) :
    Admissible π (M*M) (twice M R) (inc D k u-A k) := by
  have h := h₁.sub h₂
  rw [map_add] at h
  convert h using 1 <;> first | rfl | (unfold inc; abel)

omit [NormedSpace ℝ E] in
theorem endpoint {B : ℕ} {S : ℝ} (D : X → G) (A : X →+ G) (a : ℕ) (k l : X) (g : G)
    (v : I → X) (hk : Shift v k) (hl : Shift v l)
    (h : pr (fun i => ¬ Admissible π M R (D (v i)-A (v i))) ≤ 1/100)
    (he : pr (fun z : I × I => ¬ Join π B S D a k l g (v z.1) (v z.2)) ≤ 1/4) :
    Admissible π (total B M) (cost B M a S R) (g-A (a • k+l)) := by
  obtain ⟨i,j,hi,hj,hh⟩ := four v k l hk hl (fun u => Admissible π M R (D u-A u)) h
    (fun i j => Join π B S D a k l g (v i) (v j)) he
  have H₁ := (compare_one D A k (v i) hi.1 hi.2).times a
  have H₂ := compare_one D A l (v j) hj.1 hj.2
  have H := Admissible.add hh (H₁.add H₂)
  rw [smul_sub] at H
  rw [map_add,map_nsmul]
  convert H using 1 <;> first | rfl | abel

#print axioms endpoint
end Cyclic.Orders.Joint.Gradient
end
