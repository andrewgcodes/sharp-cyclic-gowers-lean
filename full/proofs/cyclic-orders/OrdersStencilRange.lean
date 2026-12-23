import OrdersStencilVector

/-! The walk argument is applied once to the vector
of all heights. Its new generators are flattened, and the scalar
list supplying the original errors is paid for once. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stencil
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Cyclic.Orders.NearFour.PairProof (Slot Compatible Usable Realized unaryValue Surface values)
open Formal (Valid)
open Menu (eval cost)
variable {Y : ZMod p → Vec r} {B : AxisFamily n Y} {s : Slot p j} {U : Vec d}
  {F : ZMod p → ZMod p → ℝ}


open Walks (Palette side radius₀ factor₀)
open NearFour.Exact.Spectral (boxBalls)

theorem vector {H : Type} [AddCommGroup H] [Fintype H] {f : H → Vec r}
    (hn : 1 ≤ n) (he : e ≤ n) (hl : l ≤ n^2) (hH : Fintype.card H ≤ 2^(l+1))
    (h : Palette n (boxes r e U) f) :
    ∃ (g : Idx (10001*n+1+n+n) → Vec r) (i : H → Idx (10001*n+1+n+n)),
    ∃ m ≤ factor₀*n^2*r+d, ∃ V : Vec m, ∀ a j, IBox (side*n) V ((f a - g (i a)) j) := by
  obtain ⟨S,T,hS,hT,hs⟩ := Walks.span h hn hl hH
  obtain ⟨g,i,hi⟩ := Walks.restore h hS
  have ht : Fintype.card (Fin T.card × Fin r) ≤ factor₀*n^2*r := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hT
  refine ⟨g,i,_,Nat.add_le_add_right ht _,Fin.append (flat (Prod.snd ∘ Denom.Exact.enum T)) U,?_⟩
  intro x j
  obtain ⟨a,b,ha,hb,hx⟩ := hi x
  obtain ⟨y,hy,hz⟩ := Walks.project_span (hs a b ha hb)
  change (boxes r e U).near _ (f a - f b - y) at hz
  have hh := (boxes r e U).join hx hz
  have h₁ : n+n+2^(radius₀*n) ≤ 2^((radius₀+2)*n) := by
    have hu : n ≤ 2^(radius₀*n) :=
      (Nat.le_mul_of_pos_left n (by unfold radius₀;omega)).trans Nat.lt_two_pow_self.le
    rw [add_mul,pow_add]
    have ht : 4 ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2*n by omega)
    exact (show n+n+2^(radius₀*n) ≤ 2^(radius₀*n)*4 by omega).trans (Nat.mul_le_mul_left _ ht)
  have h₂ : (radius₀+2)*n+e ≤ side*n := by unfold side; simp only [add_mul];omega
  have h₃ := ((flatten hy j).mono (show 1 ≤ side*n from Nat.mul_pos (by unfold side;omega) hn)).append
    ((Walks.from_radius (hh j) h₁).mono h₂)
  simp only [Pi.sub_apply] at h₃ ⊢
  rwa [show y j + (f x j-g (i x) j-y j) = f x j-g (i x) j by abel] at h₃

#print axioms vector
end Cyclic.Orders.Joint.Stencil
end
