import OrdersControlMultiForm
import OrdersControlFlow

/-! Group differences of ordinary multivariate polynomials lose one degree. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}
variable {p q r : Vec b → Vec d}

def Lower (G : Model d) (p : Vec b → Vec d) : Prop :=
  ∀ i, (poly b).deg (G.w i - 1) (fun t => p t i)

lemma Reg.shift (hp : Reg G p) (s : Vec b) : Reg G (fun t => p (t+s)) :=
  fun i => Bin.Drop.translated (G := flat b 0) (hp i) s

lemma Lower.regular (hp : Lower G p) : Reg G p :=
  fun i => (poly b).mono (Nat.sub_le _ _) (hp i)

lemma change_degree {f} (hf : Cross G.w k f) (hp : Reg G p) (hq : Reg G q)
    (hr : Reg G r) (hd : Lower G (fun t => p t - r t)) :
    (poly b).deg (k-1) (fun t => f (p t) (q t) - f (r t) (q t)) := by
  induction hf with
  | zero => simp only [sub_zero];exact (poly b).const _
  | pair i j =>
    simp only [← sub_mul]
    exact (poly b).mono (by have := G.positive i;omega) ((poly b).mul (hd i) (hq j))
  | @left l g i hg ih =>
    by_cases hl : l = 0
    · have hz (x y : Vec d) : g x y = 0 :=
        G.cross_vanish hg (G.level_one x) (G.level_one y) (by omega)
      simp only [hz,mul_zero,sub_zero]
      exact (poly b).const _
    have h₁ := (poly b).mul (hd i) (PolynomialOps.cross (poly b) (G := G) (p := p) (q := q) hg hp hq)
    have h₂ := (poly b).mul (hr i) ih
    have he := (poly b).add ((poly b).mono (show G.w i-1+l ≤ G.w i+l-1 by
      have := G.positive i;omega) h₁) ((poly b).mono (by omega) h₂)
    convert he using 1
    funext t
    simp only [Pi.sub_apply];ring
  | @right l g i hg ih =>
    by_cases hl : l = 0
    · have hz (x y : Vec d) : g x y = 0 :=
        G.cross_vanish hg (G.level_one x) (G.level_one y) (by omega)
      simp only [hz,mul_zero,sub_zero]
      exact (poly b).const _
    simp only [← mul_sub]
    exact (poly b).mono (by omega) ((poly b).mul (hq i) ih)
  | scale a _ ih =>
    simp only [← mul_sub]
    exact (poly b).scale _ ih
  | add _ _ ih ig =>
    simp only [add_sub_add_comm]
    exact (poly b).add ih ig
  | mono h _ ih => exact (poly b).mono (Nat.sub_le_sub_right h 1) ih

def difference (G : Model d) (p : Vec b → Vec d) (s t : Vec b) := G.mul (p (t+s)) (G.inv (p t))

theorem Reg.difference_deg (hp : Reg G p) (s : Vec b) : Lower G (difference G p s) := by
  have hd : Lower G (fun t => p (t+s) - p t) := by
    intro i
    exact (Bin.Drop.change (G := flat b 0) (f := fun t => p t i) (hp i)
      ((flat b 0).level_one s)).1
  intro i
  have h := (poly b).add (hd i) (change_degree (G.law i) (hp.shift s) hp.inv hp hd)
  convert h using 1
  funext t
  simp only [difference,Model.mul_inv,Pi.zero_apply,Pi.sub_apply]
  ring


lemma lower_sub {X : Type} (D : Grading X) {p : X → Vec d}
    (hp : ∀ i, D.deg (G.w i - 1) (fun x => p x i)) {f} (hf : Bin.Form G k f) :
    D.deg (k-1) (fun x => f (p x)) := by
  induction hf with
  | const r => exact D.const r
  | add _ _ ih ig => exact D.add ih ig
  | var i _ ih =>
    exact D.mono (by have := G.positive i; omega) (D.mul (hp i) ih)
  | mono h _ ih => exact D.mono (Nat.sub_le_sub_right h _) ih

lemma lower_decode (R : Raw d) (hp : Lower R.model p) :
    Lower R.model (fun x => R.decode (p x)) := by
  intro i
  have h : Bin.Form R.model (R.model.w i) (fun y => R.decode y i) :=
    R.decode_deg (graded R.model) (p := id) (Bin.Form.variable_at R.model) i
  exact lower_sub (poly b) (G := R.model) (p := p) hp h

#print axioms Reg.difference_deg
end Cyclic.Orders.Agreement.Multi
end
