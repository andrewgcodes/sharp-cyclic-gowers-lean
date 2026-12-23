import OrdersCoordExpChart
import Mathlib.Algebra.MvPolynomial.Eval

/-! Both directions of the chart preserve weighted polynomial degree.
As consequences we give multivariate polynomial representatives and
prove the univariate degree bound on every straight line. -/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false
variable {d : ℕ}

namespace PolynomialOps
variable {X : Type} (D : Grading X) {G : Model d} {p : X → Vec d}

lemma model_power (hp : ∀ i, D.deg (G.w i) (fun x => p x i)) (n : ℕ) :
    ∀ i, D.deg (G.w i) (fun x => G.pow (p x) n i) := by
  induction n with
  | zero => exact fun _ => D.const 0
  | succ n ih => exact prod D (p := fun x => G.pow (p x) n) (q := p) ih hp

lemma model_log (hp : ∀ i, D.deg (G.w i) (fun x => p x i)) (i : Fin d) :
    D.deg (G.w i) (fun x => G.log (p x) i) := by
  simp only [Model.log,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact D.sum (f := fun n x => G.logWeight n * G.pow (p x) n i)
    (fun n _ => D.scale _ (model_power D (G := G) (p := p) hp n i))

lemma model_exp (hp : ∀ i, D.deg (G.w i) (fun x => p x i)) :
    ∀ i, D.deg (G.w i) (fun x => G.exp (p x) i) := by
  have h (k : ℕ) : ∀ i, D.deg (G.w i) (fun x => G.liftLog (p x) k i) := by
    induction k with
    | zero => exact fun _ => D.const 0
    | succ k ih =>
      intro i
      exact D.add (ih i) (D.sub (hp i) (model_log D (G := G) (p := fun x => G.liftLog (p x) k) ih i))
  exact h (G.step+1)

end PolynomialOps

def multivariate (d : ℕ) : Grading (Vec d) where
  deg _ f := ∃ q : MvPolynomial (Fin d) ℝ, ∀ x, f x = MvPolynomial.eval x q
  const c := ⟨MvPolynomial.C c,fun _ => (MvPolynomial.eval_C _).symm⟩
  mono _ hf := hf
  add := by
    rintro k f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun x => by simp only [hp,hq,map_add]⟩
  mul := by
    rintro k l f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,fun x => by simp only [hp,hq,map_mul]⟩

def realCurve : Grading ℝ where
  deg k f := ∃ q : Polynomial ℝ, q.natDegree ≤ k ∧ ∀ t, f t = q.eval t
  const c := ⟨Polynomial.C c,by simp,by simp⟩
  mono := by
    rintro k l f h ⟨p,hp,e⟩
    exact ⟨p,hp.trans h,e⟩
  add := by
    rintro k f g ⟨p,hp,e⟩ ⟨q,hq,e'⟩
    exact ⟨p+q,Polynomial.natDegree_add_le _ _ |>.trans (max_le hp hq),by simp [e,e']⟩
  mul := by
    rintro k l f g ⟨p,hp,e⟩ ⟨q,hq,e'⟩
    exact ⟨p*q,Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [e,e']⟩

lemma realCurve_ext {k l : ℕ} {f g : ℝ → ℝ} (hf : realCurve.deg k f) (hg : realCurve.deg l g)
    (he : ∀ n : ℕ, f n = g n) (t : ℝ) : f t = g t := by
  obtain ⟨p,_,hp⟩ := hf
  obtain ⟨q,_,hq⟩ := hg
  have e : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    exact (hp n).symm.trans ((he n).trans (hq n))
  rw [hp,hq,e]

lemma realCurve_id : realCurve.deg 1 id := ⟨Polynomial.X,by simp,by simp⟩

namespace Model
variable (G : Model d)

theorem log_polynomial (i : Fin d) :
    ∃ q : MvPolynomial (Fin d) ℝ, ∀ x, G.log x i = MvPolynomial.eval x q :=
  PolynomialOps.model_log (multivariate d) (G := G) (p := id)
    (fun j => ⟨MvPolynomial.X j,fun _ => (MvPolynomial.eval_X _).symm⟩) i

theorem exp_polynomial (i : Fin d) :
    ∃ q : MvPolynomial (Fin d) ℝ, ∀ x, G.exp x i = MvPolynomial.eval x q :=
  PolynomialOps.model_exp (multivariate d) (G := G) (p := id)
    (fun j => ⟨MvPolynomial.X j,fun _ => (MvPolynomial.eval_X _).symm⟩) i

lemma exp_curve (x : Vec d) {a : ℝ → ℝ} (ha : realCurve.deg 1 a) (i : Fin d) :
    realCurve.deg (G.w i) (fun t => G.exp (a t • x) i) := by
  apply PolynomialOps.model_exp realCurve (G := G) (p := fun t => a t • x)
  intro j
  simp only [Pi.smul_apply,smul_eq_mul]
  simpa only [mul_comm (x j)] using realCurve.mono (G.positive j) (realCurve.scale (x j) ha)

theorem exp_degree (x : Vec d) (i : Fin d) :
    ∃ q : _root_.Polynomial ℝ, q.natDegree ≤ G.w i ∧ ∀ t : ℝ, G.exp (t • x) i = q.eval t :=
  G.exp_curve x realCurve_id i

#print axioms exp_polynomial
#print axioms log_polynomial
#print axioms exp_degree
end Model
end Cyclic.Orders.Nil
