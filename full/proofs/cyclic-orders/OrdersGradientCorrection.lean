import OrdersGradientIncrement

/-! A fixed choice for each increment suffices. On every internal
sum, translate the comparison for one summand and telescope the
three increments at a common successful point. -/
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

def three (M : ℕ) := (M*M)*M
def triple (M : ℕ) (R : ℝ) := M*twice M R + ((M*M:ℕ):ℝ)*R

def Good (π : E →+ G) (M : ℕ) (R : ℝ) (D : X → G) (v : I → X) (x : X) :=
  pr (fun i => ¬ Pass π M R D x (v i)) ≤ 1/20

def Fit (π : E →+ G) (M : ℕ) (R : ℝ) (D f : X → G) (v : I → X) (x : X) :=
  pr (fun i => ¬ Admissible π M R (f x-inc D x (v i))) ≤ 1/20

omit [NormedSpace ℝ E] in
theorem telescope (D f : X → G) (v : I → X) {x y : X} (hy : Shift v y)
    (hx' : Fit π M R D f v x) (hy' : Fit π M R D f v y)
    (he : Fit π M R D f v (x+y)) : Pass π (three M) (triple M R) f x y := by
  have h := (hy (fun w => ¬ Admissible π M R (f x-inc D x w))).trans
    (add_le_add hx' le_rfl)
  obtain ⟨i,h₁,h₂,h₃⟩ := Rectify.simultaneous
    (fun i => Admissible π M R (f y-inc D y (v i)))
    (fun i => Admissible π M R (f (x+y)-inc D (x+y) (v i)))
    (fun i => Admissible π M R (f x-inc D x (y+v i))) hy' he h
  have hh := (h₃.add h₁).sub h₂
  unfold inc at hh
  rw [add_assoc x y (v i)] at hh
  unfold Pass defect
  convert hh using 1 <;> first | rfl | abel

omit [NormedSpace ℝ E] in
theorem agrees (D f : X → G) (v : I → X) {x : X} (hx : Good π M R D v x)
    (hf : Fit π (M*M) (twice M R) D f v x) :
    Admissible π (three M) (triple M R) (D x-f x) := by
  obtain ⟨i,h₁,h₂,_⟩ := Rectify.simultaneous
    (fun i => Admissible π (M*M) (twice M R) (f x-inc D x (v i)))
    (fun i => Pass π M R D x (v i)) (fun i => Pass π M R D x (v i)) hf hx
    (le_trans hx (by norm_num))
  have hh := (h₁.sub h₂).neg
  unfold inc defect at hh
  convert hh using 1 <;> first | rfl | abel

omit [NormedSpace ℝ E] in
theorem correct (D : X → G) (v : I → X) (S : X → Prop) (hs : ∀ x, S x → Shift v x)
    (h : pr (fun z : I × I => ¬ Pass π M R D (v z.1) (v z.2)) ≤ 1/100) :
    ∃ f : X → G,
      (∀ x y, Valid S x y → Pass π (three (M*M)) (triple (M*M) (twice M R)) f x y) ∧
      ∀ x, S x → Good π M R D v x → Admissible π (three M) (triple M R) (D x-f x) := by
  choose! f hf using fun x hx => increments v (hs x hx) D h
  refine ⟨f,?_,fun x hx h' => agrees D f v h' (hf x hx)⟩
  rintro x y ⟨hx,hy,he⟩
  exact telescope D f v (hs y hy) (hf x hx) (hf y hy) (hf _ he)

#print axioms correct
end Cyclic.Orders.Joint.Gradient
end
