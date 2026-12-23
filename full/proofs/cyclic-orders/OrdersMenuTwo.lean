import OrdersMenuChart

/-! A scaled private word enters one menu. The length constraints
apply separately to the two parts, never to their scaled sum. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

namespace Plane
variable {p r s d n l k : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
  {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}
  {I J : Type} [Fintype I] [Fintype J] (M : Plane p r s d n A q)

theorem two_words (D : ℕ) (cols : Fin l → Index r s → ℝ)
    (f : I → ZMod p × ZMod p) (g : J → ZMod p × ZMod p) (u : I → ℤ) (v : J → ℤ)
    (hu : cost u ≤ 2^k) (hv : cost v ≤ 2^k)
    (hf : ∀ i, u i ≠ 0 → A (f i)) (hg : ∀ i, v i ≠ 0 → A (g i))
    (ht : Integral (eval (M.T ∘ f) u + D • eval (M.T ∘ g) v))
    (he : IBox (k+2*n) cols (eval (M.T ∘ g) v)) :
    (M.model D cols).admissible (k+2*n)
      (eval (Function.uncurry q ∘ f) u + D • eval (Function.uncurry q ∘ g) v) := by
  obtain ⟨a,h₀,ha,hx,h₁⟩ := M.measure D cols f u hu hf
  obtain ⟨b,_,hb,hy,h₂⟩ := M.measure D cols g v hv hg
  obtain ⟨z,hz,he⟩ := he
  rw [he] at ht hy h₂
  exact ⟨z,_,a,b,hz,h₀,ha,hb,ht,hx,hy,by rw [h₁,h₂];rfl⟩

theorem menu_box (D : ℕ) (cols : Fin l → Index r s → ℝ) (B K : ℕ)
    (hK : 2 ≤ K) (hB : k+2*n ≤ B*K)
    (hr : (B+6)*(l+((r+1)*(s+1)+(d+d))) + 1 ≤ (2^K)^3) :
    ∃ m ≤ (B+6)*(l+((r+1)*(s+1)+(d+d))), ∃ U : Fin m → V,
    ∀ {I J : Type} [Fintype I] [Fintype J]
      (f : I → ZMod p × ZMod p) (g : J → ZMod p × ZMod p) (u : I → ℤ) (v : J → ℤ),
      cost u ≤ 2^k → cost v ≤ 2^k →
      (∀ i, u i ≠ 0 → A (f i)) → (∀ i, v i ≠ 0 → A (g i)) →
      Integral (eval (M.T ∘ f) u + D • eval (M.T ∘ g) v) →
      IBox (k+2*n) cols (eval (M.T ∘ g) v) →
      IBox (8*K) U (eval (Function.uncurry q ∘ f) u + D • eval (Function.uncurry q ∘ g) v) := by
  have hsize : Sheet.size (Index r s) (Fin d) l = l + ((r+1)*(s+1)+(d+d)) := by
    simp [Sheet.size,Index]
  obtain ⟨m,hm,U,hU⟩ := (M.model D cols).private_box B hK (by rwa [hsize])
  refine ⟨m,by rwa [hsize] at hm,U,?_⟩
  intro I J _ _ f g u v hu hv hf hg ht he
  apply hU
  obtain ⟨z,x,a,b,hz,hx,ha,hb,h₁,h₂,h₃,h₄⟩ := M.two_words D cols f g u v hu hv hf hg ht he
  have H := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hB
  exact ⟨z,x,a,b,fun i => (hz i).trans (Nat.pow_le_pow_right (by decide) hB),
    fun i => (hx i).trans H,fun i => (ha i).trans H,fun i => (hb i).trans H,h₁,h₂,h₃,h₄⟩

#print axioms menu_box
end Plane
end Cyclic.Orders.Joint.Menu
end
