import OrdersScaleRegular

/-! Pass exact internal quadruples through the subtraction,
using additivity only in the fine coordinates. -/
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
open NearFour (Freiman Separate)

omit [NeZero p] in
theorem exact_internal (hf : ∀ t, Freiman (fun s => P (s,t)) (fun s => f s t)) :
    Internal π m P f := by
  intro q t h
  have hh := hf t _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2 (by abel)
  simp only [alt4,hh,add_sub_cancel_left,sub_self]
  exact ⟨0,by rw [norm_zero];positivity,map_zero _⟩

theorem subtracted (h : Nice Z n P) (hf : Separate P f) (q : ℕ) :
    Internal π m (fun z => P (z.2,z.1)) (fun t s => q • remove f F A.fine s t) := by
  apply exact_internal
  intro s x y w z hx hy hw hz he
  have h₁ := hf.1 s _ _ _ _ hx hy hw hz he
  have h₂ := Nice.fine A h s _ _ _ _ hx hy hw hz he
  simp only [remove,← smul_add,sub_add_sub_comm,h₁,← map_add,h₂]

omit [NeZero p] in
theorem Internal.weaken {n : ℕ} {S : ZMod p × ZMod p → Prop}
    (h : Internal π m P f) (hn : m ≤ n) (hs : ∀ z, S z → P z) :
    Internal π n S f :=
  fun q t ht => (h q t ⟨hs _ ht.1,hs _ ht.2.1,hs _ ht.2.2.1,hs _ ht.2.2.2⟩).mono
    (pow_le_pow_right₀ (by norm_num) hn)

omit [NeZero p] in
theorem Row.weaken {n : ℕ} {S : ZMod p × ZMod p → Prop} {x u : ZMod p → Coeff r}
    (h : Row π m P f x u F U) (hn : m ≤ n) (hs : ∀ z, S z → P z) :
    Row π n S f x u F U :=
  fun s t ht => (h s t (hs _ ht)).mono (pow_le_pow_right₀ (by norm_num) hn)

omit [NeZero p] in
theorem Coarse.weaken {n : ℕ} {S : ZMod p × ZMod p → Prop} {u : ZMod p → Coeff r}
    (h : Coarse π m P u f) (hn : m ≤ n) (hs : ∀ z, S z → P z) :
    Coarse π n S u f :=
  fun s t t' ht ht' he => (h s t t' (hs _ ht) (hs _ ht') he).mono
    (pow_le_pow_right₀ (by norm_num) hn)

#print axioms subtracted
end Cyclic.Orders.Joint.Scale
end
