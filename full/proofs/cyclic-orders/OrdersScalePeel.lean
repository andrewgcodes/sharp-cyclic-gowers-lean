import OrdersScaleMeasured

/-! Subtract the actual slope along the second coordinate. The
remainder is stable there inside each coarse class. A mixed
model for that slope also gives a slope for the remainder in
the first coordinate. -/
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
variable {a e : ℕ} {Y : ZMod p → Coeff r →+ G} {W : ZMod p → Coeff r → G}

def remove (f : ZMod p → ZMod p → G) (F : ZMod p → Coeff r →+ G)
    (x : ZMod p → Coeff r) (s t : ZMod p) := f s t - F s (x t)

def Coarse (π : Vec d →+ G) (m : ℕ) (P : ZMod p × ZMod p → Prop)
    (u : ZMod p → Coeff r) (f : ZMod p → ZMod p → G) :=
  ∀ s t t', P (s,t) → P (s,t') → u t = u t' → Close π (2^m) (f s t-f s t')

omit [NeZero p] in
theorem row_coarse {x u : ZMod p → Coeff r}
    (h : Row π m P f x u F U) :
    Coarse π (m+1) P u (remove f F x) := by
  intro s t t' ht ht' he
  have hh := Rectify.sub (h s t ht) (h s t' ht')
  rw [he] at hh
  rw [remove,remove,pow_succ,mul_two]
  convert hh using 1
  abel

theorem evaluate_error (hK : 2 ≤ K) (hC : K^7 ≤ C)
    {q : ℕ} {b : Coeff r →+ (Fin r → G)} {c : Coeff r → Fin r → G}
    {s : ZMod p} (he : Close (bundle π A.weight) (2^e)
      (q • A.pack (F s) - (b (A.fine s) + c (A.coarse s)))) (t : ZMod p) :
    Close π (r*((((K^2)^10:ℕ):ℝ)*2^e))
      (q • F s (A.fine t) -
        (row b (A.fine t) (A.fine s)+evaluate (A.fine t) (c (A.coarse s)))) := by
  have h := apply_close (A.weight_pos hK hC) (by positivity) (B:=(K^2)^10)
    (x:=A.fine t) (A.parts.small t) he
  rw [Fintype.card_fin,map_sub,map_nsmul,A.pack_apply,map_add] at h
  exact h

theorem peel (hK : 2 ≤ K) (hC : K^7 ≤ C)
    (h : represents π m A.fine A.coarse P f F Y U W)
    {q : ℕ} {b : Coeff r →+ (Fin r → G)} {c : Coeff r → Fin r → G}
    (he : ∀ s t, P (s,t) → Close (bundle π A.weight) (2^e)
      (q • A.pack (F s) - (b (A.fine s) + c (A.coarse s))))
    (ha : (q:ℝ)*2^m + r*((((K^2)^10:ℕ):ℝ)*2^e) ≤ 2^a) :
    Row π a (fun z => P (z.2,z.1))
      (fun t s => q • remove f F A.fine s t) A.fine A.coarse
      (fun t => q • Y t - row b (A.fine t))
      (fun t i => q • W t i - evaluate (A.fine t) (c i)) := by
  intro t s hs
  have hh := (Rectify.sub ((h s t hs).2.nsmul q)
    (evaluate_error A hK hC (he s t hs) t)).mono ha
  simp only [remove,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,smul_sub,smul_add] at hh ⊢
  convert hh using 1
  abel

#print axioms peel
end Cyclic.Orders.Joint.Scale
end
