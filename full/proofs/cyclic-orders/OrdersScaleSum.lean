import OrdersScaleApprox

/-! Reassemble two approximated slope terms and one arbitrary
coarse function without lifting any scaled error prematurely. -/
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
variable {a b c i j k l z : ℕ}

omit [NeZero p] in
theorem collected {x y y' w w' g : G} {q u t s : ℕ}
    (h₁ : Close π (2^i) (u • y-y'))
    (h₂ : Close π (2^j) (t • w-w'))
    (h₃ : Close π (2^k) (s • (q • (x-y)-w)-g))
    (hq : q ≤ 2^a) (hu : u ≤ 2^b) (ht : t ≤ 2^c) (hs : s ≤ 2^l)
    (hz : max (l+c+a+i) (max (l+b+j) (b+c+k)) + 2 ≤ z) :
    Close π (2^z) ((s*u*t*q) • x - ((s*t*q) • y'+(s*u) • w'+(u*t) • g)) := by
  have h := ((h₁.nsmul (s*t*q)).add (h₂.nsmul (s*u))).add (h₃.nsmul (u*t))
  have h₄ := Chart.Data.Size.num _ hq
  have h₅ := Chart.Data.Size.num _ hu
  have h₆ := Chart.Data.Size.num _ ht
  have h₇ := Chart.Data.Size.num _ hs
  have e := (((((h₇.mul h₆).mul h₄).mul (Chart.Data.Size.dy i)).add
    ((h₇.mul h₅).mul (Chart.Data.Size.dy j))).add
    ((h₅.mul h₆).mul (Chart.Data.Size.dy k))).up (k:=z) (by omega)
  apply Close.mono _ (show ((↑(s*t*q:ℕ):ℝ)*2^i+↑(s*u:ℕ)*2^j)+↑(u*t:ℕ)*2^k ≤
    2^z by simpa only [Nat.cast_mul] using e.le)
  simp only [smul_sub] at h
  simp only [← mul_smul] at h
  rw [show u*t*(s*q) = s*u*t*q by ring,show s*t*q*u = s*u*t*q by ring,
    show u*t*s=s*u*t by ring] at h
  convert h using 1
  abel

#print axioms collected
end Cyclic.Orders.Joint.Scale
end
