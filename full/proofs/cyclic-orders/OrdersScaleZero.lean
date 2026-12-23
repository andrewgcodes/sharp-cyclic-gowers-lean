import OrdersScalePeel

/-! If the map is already almost independent of one fine
variable, the remaining slopes for the other variable are
close within each coarse class on a common restriction. -/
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

omit [NeZero p] in
theorem almost_constant {x u : ZMod p → Coeff r}
    (h : Row π m P f x u F U)
    (h₀ : Coarse π m (fun z => P (z.2,z.1)) u (Function.swap f))
    {s s' : ZMod p} (he : u s = u s')
    {t t' : ZMod p} (ht : P (s,t)) (ht' : P (s',t))
    (hv : P (s,t')) (hv' : P (s',t')) (hu : u t = u t') :
    Close π (2^(m+3)) ((F s-F s') (x t) - (F s-F s') (x t')) := by
  have H (y : ZMod p) (h₁ : P (s,y)) (h₂ : P (s',y)) :
      Close π (2^(m+2)) ((F s-F s') (x y)+(U s (u y)-U s' (u y))) := by
    have hh := Rectify.sub (h₀ y s s' h₁ h₂ he) (Rectify.sub (h s y h₁) (h s' y h₂))
    rw [AddMonoidHom.sub_apply]
    apply Close.mono _ (show 2^m + (2^m+2^m:ℝ) ≤ 2^(m+2) by
      rw [pow_add];linarith only [show (0:ℝ) < 2^m by positivity])
    simp only [Function.swap] at hh
    convert hh using 1
    abel
  have he' := Rectify.sub (H t ht ht') (H t' hv hv')
  rw [hu,add_sub_add_right_eq_sub] at he'
  rwa [show m+3=m+2+1 by omega,pow_succ,mul_two]

theorem zero_test (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : 2^v+1 ≤ K) (hn : 2^n ≤ K)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (h : Row π m P f A.fine A.coarse F U)
    (h₀ : Coarse π m (fun z => P (z.2,z.1)) A.coarse (Function.swap f))
    (hl : Long π L) (hL : 2^(4*v+m+6) ≤ L)
    {s s' : ZMod p} (he : A.coarse s = A.coarse s')
    (hp : eps v ≤ pr (fun t => P (s,t) ∧ P (s',t))) :
    Admissible (bundle π A.weight) (2^(3*v)) (2^(3*v+m+3))
      (A.pack (F s)-A.pack (F s')) := by
  let S := univ.filter (fun t => P (s,t) ∧ P (s',t))
  have hm : Fintype.card (ZMod p) ≤ 2^v * S.card := by
    apply NearFour.ShortGrid.pr_card
    simpa only [S,mem_filter,mem_univ,true_and] using hp
  have h₁ : (((2^v:ℕ):ℝ)^4)*(4*2^(m+3)) ≤ L := by
    apply le_trans _ hL
    push_cast
    rw [← pow_mul,show (4:ℝ) = 2^2 by norm_num,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : 3*(((2^v:ℕ):ℝ)^3*2^(m+3)) ≤ L := by
    apply le_trans _ hL
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 2^2) (by positivity))
    rw [← pow_mul _ v 3,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have H := A.packed_test hK hC hr hB (Nat.one_le_pow _ _ (by decide)) hn S hm
    (fun x hx y hy => hs _ _ (mem_filter.mp hx).2.1 _ _ (mem_filter.mp hy).2.1)
    (F s-F s') (fun x hx y hy => almost_constant h h₀ he
      (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2)
    hl (by positivity) h₁ h₂
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul,← pow_add,
    show v*3 = 3*v by omega,show 3*v+(m+3)=3*v+m+3 by omega] at H
  exact H

#print axioms zero_test
end Cyclic.Orders.Joint.Scale
end
