import OrdersDenomExactFourDefs
import OrdersOrderedNearFourAvoid
import OrdersOrderedMass
import OrdersGowersNearFourColor
import OrdersDenomNearFourCoords

/-! Freiman thinning by one scalar coloring. Use the prime only to
integerize the lift, then choose a linear functional reflecting all
quadruple equalities and color its defect differences. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Sharp (eps)
open Finset
open scoped Classical Pointwise
set_option autoImplicit false

variable {p r n a : ℕ} [NeZero p] {Z : ZMod p → Vec r}

namespace Thin

def square (x : ZMod p × ZMod p × ZMod p × ZMod p) : Submodule ℝ (ZMod p → ℝ) where
  carrier := {g | g x.1 + g x.2.1 = g x.2.2.1 + g x.2.2.2}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq,Pi.add_apply] at *
    linarith
  zero_mem' := by simp
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq,Pi.smul_apply,← smul_add] at *
    rw [hf]

theorem integer (hZ : Lifts n Z) :
    ∃ w : ZMod p → Fin r → ℤ, ∀ x i, (w x i:ℝ) = (p:ℝ)*Z x i := by
  choose a ha using hZ.character
  choose z hz using ha
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  refine ⟨fun x i => ((a i*x).val:ℤ)+p*z i x,fun x i => ?_⟩
  rw [hz,mul_add,mul_div_cancel₀ _ hp]
  push_cast
  rfl

theorem compress (hZ : Lifts n Z) :
    ∃ g : ZMod p → ℤ, Regular n g ∧
      ∀ x y z t, g x + g y = g z + g t → Z x + Z y = Z z + Z t := by
  obtain ⟨w,hw⟩ := integer hZ
  obtain ⟨f,hf⟩ := GraphLift.avoid w (univ.image (square (p := p)))
  refine ⟨fun x => f (w x),?_,?_⟩
  · have hδ (x : ZMod p × ZMod p) (i) :
        (defect w x i:ℝ) = (p:ℝ)*defect Z x i := by
      simp only [defect,Pi.add_apply,Pi.sub_apply,Int.cast_sub,Int.cast_add,hw,mul_sub,mul_add]
    apply Regular.map (f := w) _ f
    refine (Anchor.values_le (defect w) (defect Z) ?_).trans hZ.regular
    intro x y h
    ext i
    exact Int.cast_injective (α := ℝ) ((hδ x i).trans (by rw [h,← hδ]))
  intro x y z t h
  have hs : (fun a => (f (w a):ℝ)) ∈ square (x,y,z,t) := by
    change (f (w x):ℝ) + f (w y) = f (w z) + f (w t)
    exact_mod_cast h
  ext i
  have he := hf _ (mem_image_of_mem _ (mem_univ (x,y,z,t))) hs i
  change (w x i:ℝ) + w y i = w z i + w t i at he
  simp only [hw,← mul_add] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:ℝ) ≠ 0) he

end Thin

theorem freiman_color (hZ : Lifts n Z) :
    ∃ f : ZMod p → Fin (2^(2*n+4)), ∀ i, Freiman (fun x => f x = i) Z := by
  obtain ⟨g,hg,he⟩ := Thin.compress hZ
  let V := Cube.values (defect g)
  have hV : (V-V).card ≤ 2^(2*n) := by
    rw [two_mul,pow_add]
    exact card_sub_le.trans (Nat.mul_le_mul hg hg)
  obtain ⟨f,hf⟩ := Spectrum.color _ hV
  refine ⟨f ∘ g,?_⟩
  intro i x y z t hx hy hz ht h
  apply he
  apply hf _ _ _ _ _ (hx.trans hz.symm) (hy.trans ht.symm)
  have hh := sub_mem_sub (Cube.value_mem (defect g) (x,y)) (Cube.value_mem (defect g) (z,t))
  simpa only [defect,h,sub_sub_sub_cancel_right] using hh

theorem freiman_thin (hZ : Lifts n Z) {A : ZMod p → Prop} (ha : eps a ≤ Cube.pr A) :
    ∃ S : ZMod p → Prop, (∀ x,S x → A x) ∧ eps (a+(2*n+4)) ≤ Cube.pr S ∧ Freiman S Z := by
  obtain ⟨f,hf⟩ := freiman_color hZ
  obtain ⟨i,hi⟩ := Ordered.freeze_tag (j := 2*n+4) f ha
  exact ⟨_,fun _ h => h.2,hi,fun x y z w hx hy hz hw => hf i x y z w hx.1 hy.1 hz.1 hw.1⟩

#print axioms freiman_color
#print axioms freiman_thin
end Cyclic.Orders.NearFour.Exact
end
