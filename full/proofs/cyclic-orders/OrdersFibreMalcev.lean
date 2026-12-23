import OrdersFibreMalcevLine

/-! Weighted coordinate differences determine a continuous law from
its values on the full integral grid. Both coordinate blocks are
treated independently, without assuming polynomiality of the law. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open Finset
set_option autoImplicit false
variable {d k : ℕ}

namespace GridExt

variable {w : Fin d → ℕ} {f : Vec d × Vec d → ℝ} {g : Vec d → Vec d → ℝ}

lemma word_continuous (hg : Sharp.Balance.Word w k g)
    {x y : ℝ → Vec d} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => g (x t) (y t)) := by
  induction hg with
  | const => exact continuous_const
  | left i _ ih => exact ((continuous_apply i).comp hx).mul ih
  | right i _ ih => exact ((continuous_apply i).comp hy).mul ih
  | add _ _ ih ih' => exact ih.add ih'
  | mono _ _ ih => exact ih

lemma varying_continuous (x : Vec d) (i : Fin d) :
    Continuous (fun t : ℝ => Function.update x i t) := by
  apply continuous_pi
  intro j
  by_cases e : j = i
  · simp only [e,Function.update_self]
    exact continuous_id
  · simp only [Function.update_of_ne e]
    exact continuous_const

lemma varying_degree (hw : ∀ i, 1 ≤ w i) (x : Vec d) (i : Fin d) (a : ℝ) (j : Fin d) :
    curveGrading.deg (w j) (fun n : ℤ => Function.update x i (a*n) j) := by
  by_cases e : j = i
  · subst j
    simp only [Function.update_self]
    apply curveGrading.mono (hw i)
    exact curveGrading.scale a (f := fun n : ℤ => (n:ℝ)) ⟨Polynomial.X,by simp,by simp⟩
  · simp only [Function.update_of_ne e]
    exact curveGrading.const _

lemma varying_succ (x : Vec d) (i : Fin d) (a : ℝ) (n : ℤ) :
    Function.update x i (a*↑(n+1)) = Function.update x i (a*n) + axis i a := by
  funext j
  by_cases e : j = i <;> simp [axis,e,mul_add]

lemma left (hw : ∀ i, 1 ≤ w i) (hp : (axes w).Degree k f) (hc : Continuous f)
    (hg : Sharp.Balance.Word w k g) (x y : Vec d) (i : Fin d)
    (he : ∀ n : ℤ, f (Function.update x i n,y) = g (Function.update x i n) y) :
    ∀ t : ℝ, f (Function.update x i t,y) = g (Function.update x i t) y := by
  have hu := varying_continuous x i
  apply real_line (k := k) (hc.comp (hu.prodMk (continuous_const (y := y))))
    (word_continuous hg hu continuous_const) _ _ he
  · intro a
    apply along hp (fun n => (Function.update x i (a*n),y)) (true,i,a) (hw i)
    intro n
    exact Prod.ext (varying_succ _ _ _ n) rfl
  · intro a
    exact hg.grading curveGrading (x := fun n : ℤ => Function.update x i (a*n))
      (y := fun _ => y) (varying_degree hw x i a) (fun j => curveGrading.const (y j))

lemma right (hw : ∀ i, 1 ≤ w i) (hp : (axes w).Degree k f) (hc : Continuous f)
    (hg : Sharp.Balance.Word w k g) (x y : Vec d) (i : Fin d)
    (he : ∀ n : ℤ, f (x,Function.update y i n) = g x (Function.update y i n)) :
    ∀ t : ℝ, f (x,Function.update y i t) = g x (Function.update y i t) := by
  have hu := varying_continuous y i
  apply real_line (k := k) (hc.comp ((continuous_const (y := x)).prodMk hu))
    (word_continuous hg continuous_const hu) _ _ he
  · intro a
    apply along hp (fun n => (x,Function.update y i (a*n))) (false,i,a) (hw i)
    intro n
    exact Prod.ext rfl (varying_succ _ _ _ n)
  · intro a
    exact hg.grading curveGrading (x := fun _ => x)
      (y := fun n : ℤ => Function.update y i (a*n))
      (fun j => curveGrading.const (x j)) (varying_degree hw y i a)

end GridExt

theorem axes_ext {w : Fin d → ℕ} {k : ℕ} {f : Vec d × Vec d → ℝ}
    {g : Vec d → Vec d → ℝ} (hw : ∀ i, 1 ≤ w i)
    (hp : (axes w).Degree k f) (hc : Continuous f) (hg : Sharp.Balance.Word w k g)
    (he : ∀ x y, integral x → integral y → f (x,y) = g x y) :
    ∀ x y, f (x,y) = g x y := by
  have hx (y : Vec d) (hy : integral y) : ∀ x, f (x,y) = g x y :=
    GridExt.grid (fun x => f (x,y) = g x y) (fun x h => he x y h hy)
      (fun x => GridExt.left hw hp hc hg x y)
  exact fun x => GridExt.grid (fun y => f (x,y) = g x y) (fun y h => hx y h x)
    (GridExt.right hw hp hc hg x)

#check @axes_ext
#print axioms axes_ext
end Cyclic.Orders.Nil.Malcev
end
