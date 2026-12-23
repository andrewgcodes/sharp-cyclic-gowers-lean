import OrdersScaleTail

/-! State the remaining row equation in the opposite orientation.
The only quantitative inputs here are the multiplier size and
the stored error of the first slope comparison. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
open Rectify (Long Admissible)
open Chart (Data marked)
variable [NeZero p] {K C v : ℕ} {Z : ZMod p → Vec r}
  {π : Vec d →+ G} {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
  {F : ZMod p → Coeff r →+ G} {U : ZMod p → Coeff r → G}
  {L : ℝ} (A : Data n K C Z)
open Plane (represents)
variable {a e w : ℕ} {Y : ZMod p → Coeff r →+ G} {W : ZMod p → Coeff r → G}

def secondCost (n m w a e : ℕ) := n+m+20*w+a+e+2

omit [NeZero p] in
theorem second_bound (hr : r ≤ n) {q : ℕ} (hq : q ≤ 2^a) (m w e : ℕ) :
    (q:ℝ)*2^m+r*(((((2^w:ℕ)^2)^10:ℕ):ℝ)*2^e) ≤ 2^secondCost n m w a e ∧
    (q:ℝ)*2^(m+1) ≤ 2^secondCost n m w a e := by
  have h₁ := Chart.Data.Size.num n (hr.trans Nat.lt_two_pow_self.le)
  have h₂ := Chart.Data.Size.num _ hq
  have h₃ : Chart.Data.Size (w*2*10) (((((2^w:ℕ)^2)^10):ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_pow]
    exact ((Chart.Data.Size.integer w).power 2).power 10
  unfold secondCost
  exact ⟨(((h₂.mul (Chart.Data.Size.dy m)).add
    (h₁.mul (h₃.mul (Chart.Data.Size.dy e)))).up (by omega)).le,
    ((h₂.mul (Chart.Data.Size.dy (m+1))).up (by omega)).le⟩

variable (T : Data n (2^w) C Z)

def swapSet (P : ZMod p × ZMod p → Prop) := fun z : ZMod p × ZMod p => P (z.2,z.1)

lemma swap_mass (P : ZMod p × ZMod p → Prop) : pr (swapSet P) = pr P :=
  Cube.pr_equiv (Equiv.prodComm _ _) P

theorem middle (hz : Lifts n Z) (hK : 2 ≤ 2^w) (hC : (2^w)^7 ≤ C)
    (h : represents π m T.fine T.coarse P f F Y U W)
    {q : ℕ} (hq : q ≤ 2^a) {b : Coeff r →+ (Fin r → G)} {c : Coeff r → Fin r → G}
    (he : ∀ s t, P (s,t) → Close (bundle π T.weight) (2^e)
      (q • T.pack (F s) - (b (T.fine s) + c (T.coarse s)))) :
    let g := fun t s => q • remove f F T.fine s t
    let i := secondCost n m w a e
    Coarse π i (swapSet (swapSet P)) T.coarse (Function.swap g) ∧
      ∃ (Y' : ZMod p → Coeff r →+ G) (W' : ZMod p → Coeff r → G),
        Row π i (swapSet P) g T.fine T.coarse Y' W' := by
  obtain ⟨h₁,h₂⟩ := second_bound hz.size hq m w e
  have hh : Row π m P f T.fine T.coarse F U := fun _ _ h' => (h _ _ h').1
  exact ⟨raise_coarse (row_coarse hh) (fun _ he => he) h₂,_,_,peel T hK hC h he h₁⟩

#print axioms middle
end Cyclic.Orders.Joint.Scale
end
