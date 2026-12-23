import OrdersRelayProduct

/-! An additive inverse on the listed columns and
input values suffices. The readout vectors need not themselves
belong to the span used for the scalar encoding. -/
noncomputable section
namespace Cyclic.Orders.Joint.Relay
open Finset
open Denom.Exact (IBox ev)
open NearFour (Vec Regular)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Three (Small)
open Menu (eval)
open Walks (Palette)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n b d e r l m k t : ℕ} [NeZero m] {W : Vec d}


variable {P : Fin k → ℝ} {a : Vec r →+ ℝ} {b₀ : ℝ →+ Vec r}

lemma unembed (ha : ∀ i, b₀ (a (data r W i)) = data r W i)
    {x : Vec r} (hx : b₀ (a x) = x)
    {q : ℕ} {z : Fin k → ℤ} {c : ℝ}
    (h : IBox n (a ∘ data r W) (q • a x - (c+eval P z))) :
    ∀ i, IBox n W ((q • x - (b₀ c + eval (b₀ ∘ P) z)) i) := by
  have hv := Response.words b₀ h
  have he : b₀ ∘ (a ∘ data r W) = data r W := funext ha
  rw [he,map_sub,map_nsmul,hx,map_add,← Menu.eval_map] at hv
  exact decode hv

def Description (n : ℕ) (W : Vec d) (f : ZMod m → Vec r) :=
  ∃ (q k : ℕ) (z : ZMod m → Fin k → ℤ) (P : Fin k → Vec r) (T : ZMod m → Vec r),
    1 ≤ q ∧ q ≤ 2^n ∧ Digits.Tuple n z ∧ Small n T ∧
    ∀ x i, IBox n W ((q • f x - (T x + eval P (z x))) i)

theorem restore {f : ZMod m → Vec r}
    (hD : ∀ i, b₀ (a (data r W i)) = data r W i)
    (hf : ∀ x, b₀ (a (f x)) = f x)
    (h : Digits.Description n (a ∘ data r W) (a ∘ f)) :
    Description n W f := by
  obtain ⟨q,k,z,P,T,hq,hq',hz,hT,he⟩ := h
  refine ⟨q,k,z,b₀ ∘ P,b₀ ∘ T,hq,hq',hz,?_,fun x => unembed hD (hf x) (he x)⟩
  exact Digits.after hT _ (fun x y hxy => congrArg b₀ hxy)

#print axioms restore
end Cyclic.Orders.Joint.Relay
end
