import OrdersClockReadInteger

/-! Only joint defects are counted. A deterministic
function of an earlier code adds no labels. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)



variable {H I L : Type} [Fintype H] [Fintype I]

lemma pull {f : I → L} (h : Small n f) (g : H → I) : Small n (f ∘ g) := by
  apply le_trans _ h
  apply card_le_card
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  exact Cube.value_mem f _

lemma after {f : H → L} (h : Small n f) {G : Type} (g : H → G)
    (hc : ∀ x y, f x = f y → g x = g y) : Small n g := by
  let T := Cube.values f
  have hh (x : ↥T) : ∃ i, f i = x.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp x.property
    exact ⟨i,hi⟩
  choose u hu using hh
  have he : Cube.values g ⊆ (univ : Finset (↥T)).image (fun i => g (u i)) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨⟨f x,Cube.value_mem f x⟩,mem_univ _,hc _ _ (hu _)⟩
  exact (card_le_card he).trans (card_image_le.trans
    (by rw [card_univ,Fintype.card_coe];exact h))

#print axioms after
end Cyclic.Orders.Joint.Digits
end
