import OrdersModelBase

/-! Substitution of arbitrary-step laws in a graded function algebra. -/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false
variable {d k : ℕ} {X : Type}
namespace PolynomialOps
variable (D : Grading X)
variable {G : Model d} {p q : X → Vec d}

lemma cross {f} (hf : Cross G.w k f) (hp : ∀ i, D.deg (G.w i) (fun x => p x i))
    (hq : ∀ i, D.deg (G.w i) (fun x => q x i)) :
    D.deg k (fun x => f (p x) (q x)) := by
  induction hf with
  | zero => exact D.const 0
  | pair i j => exact D.mul (hp i) (hq j)
  | left i _ ih => exact D.mul (hp i) ih
  | right i _ ih => exact D.mul (hq i) ih
  | scale r _ ih => exact D.scale r ih
  | add _ _ ih ig => exact D.add ih ig
  | mono h _ ih => exact D.mono h ih

lemma prod (hp : ∀ i, D.deg (G.w i) (fun x => p x i))
    (hq : ∀ i, D.deg (G.w i) (fun x => q x i)) (i : Fin d) :
    D.deg (G.w i) (fun x => G.mul (p x) (q x) i) := by
  simpa only [sub_add_cancel] using D.add (cross D (G.law i) hp hq) (D.add (hp i) (hq i))

lemma inv (hp : ∀ i, D.deg (G.w i) (fun x => p x i)) (i : Fin d) :
    D.deg (G.w i) (fun x => G.inv (p x) i) := by
  suffices ∀ n i, D.deg (G.w i) (fun x => G.solve (p x) n i) from this G.step i
  intro n
  induction n with
  | zero => exact fun _ => D.const 0
  | succ n ih => exact fun j => D.sub (ih j) (prod D hp ih j)

end PolynomialOps

namespace Model
variable {G : Model d} {f g : ℤ → Vec d}

lemma Curve.mul (hf : G.Curve f) (hg : G.Curve g) : G.Curve (fun n => G.mul (f n) (g n)) :=
  PolynomialOps.prod curveGrading (G := G) (p := f) (q := g) hf hg

lemma Curve.inv (hf : G.Curve f) : G.Curve (fun n => G.inv (f n)) :=
  PolynomialOps.inv curveGrading (G := G) (p := f) hf

lemma curve_const (G : Model d) (x : Vec d) : G.Curve (fun _ => x) :=
  fun i => curveGrading.const (x i)

end Model
#print axioms PolynomialOps.prod
#print axioms PolynomialOps.inv
#print axioms Model.Curve.mul
#print axioms Model.Curve.inv
end Cyclic.Orders.Nil
