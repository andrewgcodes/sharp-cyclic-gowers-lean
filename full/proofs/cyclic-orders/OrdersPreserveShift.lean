import OrdersPreserveCompanion

/-! Encode the transverse assertion as a fit on every
slice. The constant case means small variation along the
existing coarse classes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Preserve
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts StableGrid)
open NearFour.ShortGrid (Coeff)
open NearFour.Metric (Close)
open Joint.Scale (Row Coarse remove swapSet enlarge enlargeCost residualCost secondCost)
open Joint.Chart (Data)
open Joint.Chart.Data (laterBase)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m K C v w : ℕ} [NeZero p] {Z : ZMod p → Vec r}
    {G : Type} [AddCommGroup G] {π : Vec d →+ G} {L : ℝ}
    {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
    {F Y : ZMod p → Coeff r →+ G} {U V : ZMod p → Coeff r → G}
    (A : Data n K C Z) {frozen : Prop}

open Response (Point)
open Response.Return.Anchored.Plan.Packet (location point locate)
open Response.TripleSlope (entry companion Law)
open Response.Refine (Frame Good)
variable {i j l : Fin 3} {D : Point (ZMod p) → Prop} {g : Point (ZMod p) → G}
    (T : Frame p i j l)

theorem slices (h : GoodAt π m D A g j frozen) :
    ∀ z, transverse π m (T.slice D z) (slice T g z) A frozen := by
  intro z
  rw [GoodAt] at h
  rw [transverse]
  by_cases he : frozen
  · rw [if_pos he] at h ⊢
    intro x y y' hy hy' hv
    have hp : companion j (T.path z x y) = companion j (T.path z x y') :=
      ((T.panel z).within_j x y).trans ((T.panel z).within_j x y').symm
    exact h _ _ hy hy' hp (by rw [← locate,← locate,(T.panel z).second,(T.panel z).second,hv])
  rw [if_neg he] at h ⊢
  obtain ⟨B,b,hb⟩ := h
  refine ⟨fun x => B (companion j (T.path z x 0)),fun x => b (companion j (T.path z x 0)),?_⟩
  intro x y hy
  have hu := hb (T.path z x y) hy
  rw [(T.panel z).within_j,← locate,(T.panel z).second] at hu
  exact hu

theorem restore (h : ∀ z, transverse π m (T.slice D z) (slice T g z) A frozen) :
    GoodAt π m D A g j frozen := by
  unfold transverse at h
  rw [GoodAt]
  by_cases he : frozen
  · simp only [he,if_true] at h ⊢
    intro x y hx hy hc hv
    obtain ⟨⟨z,s,t⟩,rfl⟩ := T.order.surjective x
    obtain ⟨⟨z',s',t'⟩,rfl⟩ := T.order.surjective y
    change companion j (T.path z t s) = companion j (T.path z' t' s') at hc
    have h₀ := congrArg (recover j l) hc
    have h₁ := congrArg (recover j i) hc
    rw [(recover_row T _ _ _).2,(recover_row T _ _ _).2] at h₀
    rw [(recover_row T _ _ _).1,(recover_row T _ _ _).1] at h₁
    subst z' t'
    change A.coarse (entry j (T.path z t s)) = A.coarse (entry j (T.path z t s')) at hv
    rw [← locate,← locate,(T.panel z).second,(T.panel z).second] at hv
    exact h z t s s' hx hy hv
  simp only [he,if_false] at h ⊢
  choose B b hb using h
  refine ⟨fun v => B (recover j l v) (recover j i v),fun v => b (recover j l v) (recover j i v),?_⟩
  intro x hx
  obtain ⟨⟨z,s,t⟩,rfl⟩ := T.order.surjective x
  have h₀ := recover_row T z t s
  change Close π (2^m) (g (T.path z t s) -
    (B (recover j l (companion j (T.path z t s))) (recover j i (companion j (T.path z t s)))
      (A.fine (entry j (T.path z t s))) +
    b (recover j l (companion j (T.path z t s))) (recover j i (companion j (T.path z t s)))
      (A.coarse (entry j (T.path z t s)))))
  rw [h₀.1,h₀.2,← locate,(T.panel z).second]
  exact hb z t s hx

#print axioms slices
#print axioms restore
end Cyclic.Orders.Joint.Preserve
end
