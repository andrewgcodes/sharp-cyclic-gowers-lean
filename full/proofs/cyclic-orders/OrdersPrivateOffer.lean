import OrdersPrivateReady

/-! An application of the correction construction to an actual
family of translated charts. Every point with the same label can
test the chosen output, including unrelated supports. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
open Response (LocalPlane)
variable {V J X : Type} [AddCommGroup V] [Module ℝ V] [Fintype J]
  {p n k b d r s n' d' r' s' m l u t g L bits o : ℕ} [Fact (Nat.Prime p)]

set_option maxHeartbeats 1200000 in
theorem offer [NeZero u] {S : J → ZMod p → Prop} (hS : ∀ j, eps k ≤ pr (S j))
    (hp : 2^(k+1) ≤ p) (a a₀ : ZMod p)
    {A B : ZMod p × ZMod p → Prop} {q q' : ZMod p → ZMod p → Fin L → V}
    (M : Plane p r s d n A q) (N : Plane p r' s' d' n' B q')
    (x : J → ZMod p) (c : ZMod p) (w : J → ℤ) (j₀ : J)
    (hw : cost w ≤ 2^b) (hw' : ∑ j, w j = 0)
    (hs : ∀ j, w j ≠ 0 → S j a ∧ S j a₀)
    (ha : ∀ j, w j ≠ 0 → ∀ z, S j z → A (z,x j))
    (hb : ∀ j, w j ≠ 0 → ∀ z, S j z → B (z,c))
    (hy : eval (fun j => aug (M.Y (x j))) w = 0)
    (href : eval (q a₀ ∘ x) w = 0)
    (hx : eval x w = 0)
    (D : X → Prop) (label : X → ZMod p) (P : Seed p u l → X → Fin L → Fin g → V)
    (A' : Fin L → ZMod p × ZMod p → Prop)
    (G : Fin L → ZMod p → ZMod p → V)
    (H : ∀ i, LocalPlane m o (A' i) (G i)) (α β : Fin L → ZMod p)
    (f : J → ZMod p → V) (h : J → Fin L → V)
    (he : ∀ j z, S j z → ∀ i, f j z - G i (z+α i) (x j+β i) =
      q z (x j) i + q' z c i + h j i)
    (hA : ∀ i j z, S j z → A' i (z+α i,x j+β i))
    (hP : ∀ σ y, D y → label y = c → ∀ i, (H i).plane.Serves b (k+2) t σ (P σ y i) bits) :
    ∃ T : ZMod p → Prop,
      eps (ticket (k+2) n b r d n' r' d' (m+1) L (Fintype.card J)) ≤ pr T ∧
      ∀ σ : Seed p u l, Covers T (2^t) σ →
      ∃ v, Offer D label (P σ) bits c (eval (M.hidden a ∘ x) w) v := by
  let Z := fun i => shifted (H i).plane.Z (α i)
  have hr (i) : Fintype.card (Option (Fin (H i).r)) ≤ m+1 := by
    rw [Fintype.card_option,Fintype.card_fin]
    exact Nat.succ_le_succ (H i).plane.hz.size
  have hz (i) : ∃ χ, RegularLift (Z i) χ := aug_lift (H i).plane.hz _
  have hZ (i z) : Bounded (m+1) (Z i z) :=
    (shifted_bound (H i).plane.hz _ z).mono (Nat.le_succ _)
  let g' := fun i j z => G i (z+α i) (x j+β i)
  obtain ⟨T,hT,ht⟩ := measured_response hS hp a a₀ M N x c w j₀ hw hw' hs ha hb hy href
    Z hr hz hZ f g' h he
  rw [Fintype.card_fin] at hT
  refine ⟨T,hT,fun σ hσ => ?_⟩
  obtain ⟨C,e,hc,he',hal⟩ := ht σ hσ
  refine ⟨C.result f,?_⟩
  intro y hD hy' i
  rw [← he',sub_sub_cancel]
  exact hP σ y hD hy' i C e j₀ x (α i) (β i) hw hw' hx hs (hA i) hc (hal i)

#print axioms offer
end Cyclic.Orders.Joint.Menu
end
