import OrdersScaleRestricted

/-! After the second slope is subtracted, the remainder has
small oscillation in both coarse variables. -/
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
variable {q a e : ℕ} {T : ZMod p × ZMod p → Prop} {ref : Coeff r → ZMod p}

theorem zero_oscillation (hK : 2 ≤ K) (hC : K^7 ≤ C)
    (h₀ : Coarse π m (fun z => P (z.2,z.1)) A.coarse (Function.swap f))
    (ht : ∀ z, T z → P z)
    (he : ∀ s t, T (s,t) → Close (bundle π A.weight) (2^e)
      (q • (A.pack (F s)-A.pack (F (ref (A.coarse s))))))
    (ha : (q:ℝ)*2^m + r*((((K^2)^10:ℕ):ℝ)*(2^e+2^e)) ≤ 2^a) :
    Coarse π a (fun z => T (z.2,z.1)) A.coarse
      (fun t s => q • remove f F A.fine s t) := by
  intro t s s' h₁ h₂ hu
  have h₃ := he _ _ h₁
  rw [hu] at h₃
  have hh := Rectify.sub h₃ (he _ _ h₂)
  rw [← smul_sub,sub_sub_sub_cancel_right] at hh
  have H := apply_close (A.weight_pos hK hC) (by positivity) (B:=(K^2)^10)
    (x:=A.fine t) (A.parts.small t) hh
  rw [Fintype.card_fin,map_nsmul,map_sub,A.pack_apply,A.pack_apply] at H
  have hi := (Rectify.sub ((h₀ _ _ _ (ht _ h₁) (ht _ h₂) hu).nsmul q) H).mono ha
  simp only [Function.swap,remove,smul_sub] at hi ⊢
  convert hi using 1
  abel

omit [NeZero p] in
theorem raise_coarse {u : ZMod p → Coeff r}
    (h : Coarse π m P u f) (ht : ∀ z, T z → P z)
    (ha : (q:ℝ)*2^m ≤ 2^a) :
    Coarse π a T u (fun s t => q • f s t) := by
  intro s t t' h₁ h₂ he
  rw [← smul_sub]
  exact ((h _ _ _ (ht _ h₁) (ht _ h₂) he).nsmul q).mono ha

#print axioms zero_oscillation
end Cyclic.Orders.Joint.Scale
end
