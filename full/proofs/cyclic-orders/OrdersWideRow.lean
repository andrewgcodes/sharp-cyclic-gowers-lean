import OrdersWideIntersection
import OrdersRectNearFourBoxes

/-! Keep the common error progression separate from
the quadratic private list for each row. The private coefficients
have absolute value at most two. -/
noncomputable section
namespace Cyclic.Orders.Joint.Wide
open Finset
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {t b n A d d₀ : ℕ}


open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (ev enum)
open Ordered (Idx)
open Walks (factor₀ side radius₀ Palette)
open Menu (eval cost)
variable {m e k l : ℕ} {H I : Type} [AddCommGroup H] [Fintype H]
    [Fintype I] [Nonempty I] {P : Fin d → ℝ} {W : Fin d₀ → ℝ}

def Pair (P : Fin d → ℝ) (W : Fin d₀ → ℝ) (m e : ℕ) (v : ℝ) :=
  ∃ x y, IBox m P x ∧ IBox e W y ∧ x+y=v

open Walks (span restore project_span from_radius)

theorem row {f : H → ℝ} (hn : 1 ≤ n) (he : e ≤ n) (hl : l ≤ n^2)
    (hH : Fintype.card H ≤ 2^(l+1)) (h : Palette n (boxBalls e W) f) :
    ∃ (g : Idx (10001*n+1+n+n) → ℝ) (i : H → Idx (10001*n+1+n+n)),
      ∃ P : Fin (factor₀*n^2) → ℝ, ∀ x, Pair P W 1 (side*n) (f x - g (i x)) := by
  obtain ⟨S,T,hS,hT,hs⟩ := Walks.span h hn hl hH
  obtain ⟨g,i,hi⟩ := restore h hS
  obtain ⟨Q,hQ⟩ := Three.box_pad hT (Prod.snd ∘ enum T)
  refine ⟨g,i,Q,?_⟩
  intro x
  obtain ⟨a,b,ha,hb,hx⟩ := hi x
  obtain ⟨y,hy,hz⟩ := project_span (hs a b ha hb)
  change (boxBalls e W).near _ (f a - f b - y) at hz
  have hh := (boxBalls e W).join hx hz
  have h₁ : n+n+2^(radius₀*n) ≤ 2^((radius₀+2)*n) := by
    have hu : n ≤ 2^(radius₀*n) :=
      (Nat.le_mul_of_pos_left n (by unfold radius₀;omega)).trans Nat.lt_two_pow_self.le
    rw [add_mul,pow_add]
    have ht : 4 ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*n by omega)
    exact (show n+n+2^(radius₀*n) ≤ 2^(radius₀*n)*4 by omega).trans (Nat.mul_le_mul_left _ ht)
  have h₂ : (radius₀+2)*n+e ≤ side*n := by unfold side; simp only [add_mul];omega
  exact ⟨y,_,hQ _ _ hy,(from_radius hh h₁).mono h₂,by abel⟩

#print axioms row
end Cyclic.Orders.Joint.Wide
end
