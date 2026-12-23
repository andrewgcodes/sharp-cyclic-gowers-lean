import OrdersMenuOrientation

/-! The plane pays once for its generators. They handle all
coded responses in the chosen orientation and all integral
tensor words. Neither the digit string nor the endpoints are
needed when selecting the generators. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Cyclic.Orders.Joint.Dilation (Seed mult)

namespace Plane
variable {p r s d n m k l t j h : ℕ} [Fact (Nat.Prime p)]
  {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [AddCommGroup V] [Module ℝ V]
  {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

theorem uniform (M : Plane p r s d n A q) (e : Index r s → I × J)
    (a : I → ZMod p) (σ : Seed p m h) (B K : ℕ)
    (hK : 2 ≤ K) (hB : k+2*n ≤ B*K)
    (hr : (B+6)*(price I J h+((r+1)*(s+1)+(d+d))) + 1 ≤ (2^K)^3) :
    ∃ b ≤ (B+6)*(price I J h+((r+1)*(s+1)+(d+d))), ∃ U : Fin b → V,
    (∀ {F : Type} [Fintype F] (f : F → ZMod p × ZMod p) (u : F → ℤ),
      cost u ≤ 2^k → (∀ i, u i ≠ 0 → A (f i)) →
      Integral (eval (M.T ∘ f) u) → IBox (8*K) U (eval (Function.uncurry q ∘ f) u)) ∧
    ∀ {F G : Type} [Fintype F] [Fintype G]
      (f : F → ZMod p × ZMod p) (g : G → ZMod p × ZMod p) (u : F → ℤ) (w : G → ℤ),
      cost u ≤ 2^k → cost w ≤ 2^k →
      (∀ i, u i ≠ 0 → A (f i)) → (∀ i, w i ≠ 0 → A (g i)) →
      ∀ {l t j o : ℕ} (c : Dilation.Strings (2^t) h) (x v : I → ℝ) (y : J → ℝ),
      h ≤ 2^o → max l (o+t)+1+j ≤ k+2*n →
      Reads a x (mult σ.1 * Dilation.code σ.2 c) → Reads a v (Dilation.code σ.2 c) →
      Bounded l v → Integral y → Bounded j y →
      eval (M.T ∘ f) u = pull e (times x y) →
      eval (M.T ∘ g) w = pull e (times v (-y)) →
      IBox (8*K) U (eval (Function.uncurry q ∘ f) u +
        mult σ.1 • eval (Function.uncurry q ∘ g) w) := by
  let cols := pull e ∘ columns (seed a σ.2) J
  rw [← price_eq] at hr ⊢
  obtain ⟨b,hb,U,H⟩ := M.menu_box (mult σ.1) cols B K hK hB hr
  refine ⟨b,hb,U,?_,?_⟩
  · intro F _ f u hu hf ht
    have h₀ : cost (0 : F → ℤ) ≤ 2^k := by simp [cost]
    have hz {W : Type} [AddCommGroup W] (v : F → W) : eval v 0 = 0 := by simp [eval]
    have h' := H f f u 0 hu h₀ hf (by simp) (by rwa [hz,smul_zero,add_zero])
      (by rw [hz];exact IBox.zero _ _)
    rwa [hz,smul_zero,add_zero] at h'
  intro F G _ _ f g u w hu hw hf hg l t j o c x v y hh hc hx hv hb' hy hy' h₁ h₂
  obtain ⟨h₃,h₄⟩ := routed e σ c hh hx hv hb' hy hy'
  apply H f g u w hu hw hf hg
  · rwa [h₁,h₂]
  rw [h₂]
  exact h₄.mono hc

#print axioms uniform
end Plane
end Cyclic.Orders.Joint.Menu
end
