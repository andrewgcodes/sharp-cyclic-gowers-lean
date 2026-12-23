import OrdersTensorBiAffine

/-! The ordinary term cancels exactly in each
supported square on the actual domain. This applies to the
real and the upper component at once. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Refine (used shadow left right)
open Return.Anchored.Plan.Packet (point)
variable {S} {i : Fin 3}
    {U V W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]


lemma Sheet.Ordinary.pure (h : S.Ordinary D) : Separate3 D S.pure := by
  constructor
  · intro a b x y z w hx hy hz hw he
    simp only [Sheet.pure,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (h.single i).first a b x y z w hx hy hz hw he
  · intro a b x y z w hx hy hz hw he
    simp only [Sheet.pure,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (h.single i).second a b x y z w hx hy hz hw he
  intro a b x y z w hx hy hz hw he
  simp only [Sheet.pure,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (h.single i).third a b x y z w hx hy hz hw he

lemma Sheet.Ordinary.line (h : S.Ordinary D) {a b : ZMod p} {u : Point (ZMod p)}
    (hf : Separate3 D F) (hu : Quad (D ∘ point i a b) u) :
    alt4 (S.bare ∘ point i a b) u = 0 ∧ alt4 (S.target F ∘ point i a b) u = 0 := by
  have he : Freiman (D ∘ point i a b) (S.pure ∘ point i a b) := by
    fin_cases i
    · exact h.pure.first a b
    · exact h.pure.second a b
    exact h.pure.third a b
  have hz := Alternating.zero he hu
  have hr := Alternating.zero (Refine.on_line hf i a b) hu
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  simp only [alt4,Function.comp_apply,Prod.fst_sub,Prod.fst_add,Prod.snd_sub,Prod.snd_add,
    Prod.fst_zero,Prod.snd_zero] at h₁ h₂ hr
  constructor
  · simp only [alt4,Function.comp_apply,Sheet.bare]
    convert congrArg Neg.neg h₂ using 1 <;> abel
  simp only [alt4,Function.comp_apply,Sheet.target]
  convert (show S.D • _ - _ = (0:ℝ) from
    (congrArg₂ (fun x y : ℝ => S.D • x - y) hr h₁).trans (by simp)) using 1
  simp only [smul_add,smul_sub]
  abel

#print axioms Sheet.Ordinary.pure
#print axioms Sheet.Ordinary.line

end Cyclic.Orders.Joint.Response
end
