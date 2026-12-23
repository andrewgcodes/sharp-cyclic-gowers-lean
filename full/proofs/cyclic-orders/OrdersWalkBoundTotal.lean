import OrdersWalkBoundTags

/-! A common integral list for the whole function up
to a single tag. The old error list is appended just once. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



open Ordered (Idx)
open Denom.Exact (IBox ev enum total_box)
open NearFour.Exact.Spectral (boxBalls)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
    {B : Balls V} {f : H → V}

def side := radius₀ + 3
def tagBits := 10004

theorem on_all {P : Fin d → V} (hn : 1 ≤ n) (he : e ≤ n) (hl : l ≤ n^2)
    (hH : Fintype.card H ≤ 2^(l+1)) (h : Palette n (boxBalls e P) f) :
    ∃ (g : Idx (10001*n+1+n+n) → V) (i : H → Idx (10001*n+1+n+n)),
    ∃ r ≤ factor₀*n^2+d, ∃ W : Fin r → V,
      ∀ x, IBox (side*n) W (f x - g (i x)) := by
  obtain ⟨S,T,hS,hT,hs⟩ := span h hn hl hH
  obtain ⟨g,i,hi⟩ := restore h hS
  refine ⟨g,i,T.card+d,Nat.add_le_add_right hT _,Fin.append (Prod.snd ∘ enum T) P,?_⟩
  intro x
  obtain ⟨a,b,ha,hb,hx⟩ := hi x
  obtain ⟨y,hy,hz⟩ := project_span (hs a b ha hb)
  change (boxBalls e P).near _ (f a - f b - y) at hz
  have hh := (boxBalls e P).join hx hz
  have h₁ : n+n+2^(radius₀*n) ≤ 2^((radius₀+2)*n) := by
    have hu : n ≤ 2^(radius₀*n) :=
      (Nat.le_mul_of_pos_left n (by unfold radius₀;omega)).trans Nat.lt_two_pow_self.le
    rw [add_mul,pow_add]
    have ht : 4 ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*n by omega)
    exact (show n+n+2^(radius₀*n) ≤ 2^(radius₀*n)*4 by omega).trans (Nat.mul_le_mul_left _ ht)
  have h₂ : (radius₀+2)*n+e ≤ side*n := by unfold side; simp only [add_mul];omega
  have h₃ := (hy.mono (show 1 ≤ side*n from Nat.mul_pos (by unfold side;omega) hn)).append ((from_radius hh h₁).mono h₂)
  rwa [show y + (f x-g (i x)-y) = f x-g (i x) by abel] at h₃

#print axioms on_all
end Cyclic.Orders.Joint.Walks
end
