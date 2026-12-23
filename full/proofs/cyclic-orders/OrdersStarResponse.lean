import OrdersStarPurity

/-! One measured letter. The fibre is selected before the
seed. A successful code supplies one and the same response for
every replica, with the two budgets required by the plane. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
variable {V J L : Type} [AddCommGroup V] [Module ℝ V] [Fintype J] [Fintype L]
  {p n k b d r s n' d' r' s' m : ℕ} [Fact (Nat.Prime p)]

def ticket (k n b r d n' r' d' m l j : ℕ) :=
  starPrice k n b r d j + starPrice k n' b r' d' j + ((k+m+1+2)*(j*m))*l

set_option maxHeartbeats 800000 in
theorem response {S : J → ZMod p → Prop} (hS : ∀ j, eps k ≤ pr (S j))
    (hp : 2^(k+1) ≤ p) (a a₀ : ZMod p)
    {A B : ZMod p × ZMod p → Prop} {q q' : ZMod p → ZMod p → L → V}
    (M : Plane p r s d n A q) (N : Plane p r' s' d' n' B q')
    (x : J → ZMod p) (c : ZMod p) (w : J → ℤ) (j₀ : J)
    (hw : cost w ≤ 2^b) (hw' : ∑ j, w j = 0)
    (hs : ∀ j, w j ≠ 0 → S j a ∧ S j a₀)
    (ha : ∀ j, w j ≠ 0 → ∀ z, S j z → A (z,x j))
    (hb : ∀ j, w j ≠ 0 → ∀ z, S j z → B (z,c))
    (hy : eval (fun j => aug (M.Y (x j))) w = 0)
    {R : L → Type} [∀ i, Fintype (R i)] (Z : ∀ i, ZMod p → R i → ℝ)
    (hr : ∀ i, Fintype.card (R i) ≤ m) (hz : ∀ i, ∃ α, RegularLift (Z i) α)
    (hZ : ∀ i z, Bounded m (Z i z))
    (f : J → ZMod p → V) (g : L → J → ZMod p → V) (h : J → L → V)
    (he : ∀ j z, S j z → ∀ i, f j z - g i j z = q z (x j) i + q' z c i + h j i) :
    ∃ T : ZMod p → Prop,
      eps (ticket (k+2) n b r d n' r' d' m (Fintype.card L) (Fintype.card J)) ≤ pr T ∧
      ∀ {u l t : ℕ} [NeZero u] (σ : Seed p u l), Covers T (2^t) σ →
      ∃ (C : Correction S w a a₀ (k+2) T (mult σ.1)) (e : Dilation.Strings (2^t) l),
        C.l-C.m = Dilation.code σ.2 e ∧
        (∀ i, C.result f - C.result (g i) = eval (fun j => q a (x j) - q a₀ (x j)) w i) ∧
        ∀ i t v, T t → T v → Aligned C.u (Z i) j₀ t v := by
  let U := fun t j => Classical.choice (walk (S j) (hS j) hp t)
  obtain ⟨T,hT,H⟩ := tag_fibre U M N x c w j₀ hw hw' ha hb hy Z hr hz hZ
  refine ⟨T,hT,?_⟩
  intro u l t _ σ hσ
  obtain ⟨e,i,j,l',m',hi,hj,hl,hm,he',heq⟩ := hσ (a-a₀)
  rw [he'] at heq
  let C : Correction S w a a₀ (k+2) T (mult σ.1) := ⟨U,i,j,l',m',hi,hj,hl,hm,heq⟩
  refine ⟨C,e,he'.symm,?_,fun i t v ht hv => (H t v ht hv).2.2.2 i⟩
  exact C.purity f g (fun j z => q z (x j)) (fun z => q' z c) h hs he hw'
    (fun t v ht hv => (H t v ht hv).1) (fun t v ht hv => (H t v ht hv).2.1)
    (fun t v ht hv => (H t v ht hv).2.2.1 h)

#print axioms response
end Cyclic.Orders.Joint.Menu
end
