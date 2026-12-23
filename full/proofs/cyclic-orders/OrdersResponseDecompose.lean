import OrdersResponseRows

/-! The same completions serve every projected row. After the
change of variables the translated triple depends on the input by
a constant shift. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V]

structure Decomposition (E : Point H → Prop) (F : Point H → V) (v : Point H)
    (R S T : H → H → V) : Prop where
  first : Separate (fstDom E) R
  second : Separate (sndDom E) S
  third : Separate (trdDom E) T
  eq : ∀ z, E z → F z = F (z+v) + R z.2.1 z.2.2 + S z.1 z.2.2 + T z.1 z.2.1

theorem decompose {E D : Point H → Prop} {F : Point H → V}
    (h : Separate3 D F) {c d c' d' : Point H} (hs : ∀ z, E z → Paired D c d c' d' z) :
    ∃ R S T, Decomposition E F (shift c d c' d') R S T := by
  let v := shift c d c' d'
  refine ⟨fun b w => firstRow F c d b w - firstRow F c' d' (b+v.2.1) (w+v.2.2),
    fun a w => secondRow F c' d' (a+v.1) (w+v.2.2) - secondRow F c d a w,
    fun a b => thirdRow F c d a b - thirdRow F c' d' (a+v.1) (b+v.2.1),?_,?_,?_,?_⟩
  · refine pair_sub (pair_map (row₁ h c d) stay stay ?_)
      (pair_map (row₁ h c' d') (slide v.2.1) (slide v.2.2) ?_)
    · rintro b w ⟨a,ha⟩
      exact ⟨a,(hs _ ha).1⟩
    rintro b w ⟨a,ha⟩
    exact ⟨a+v.1,(hs _ ha).2⟩
  · refine pair_sub (pair_map (row₂ h c' d') (slide v.1) (slide v.2.2) ?_)
      (pair_map (row₂ h c d) stay stay ?_)
    · rintro a w ⟨b,hb⟩
      exact ⟨b+v.2.1,(hs _ hb).2⟩
    rintro a w ⟨b,hb⟩
    exact ⟨b,(hs _ hb).1⟩
  · refine pair_sub (pair_map (row₃ h c d) stay stay ?_)
      (pair_map (row₃ h c' d') (slide v.1) (slide v.2.1) ?_)
    · rintro a b ⟨w,hw⟩
      exact ⟨w,(hs _ hw).1⟩
    rintro a b ⟨w,hw⟩
    exact ⟨w+v.2.2,(hs _ hw).2⟩
  intro z hz
  have e := expansion h (hs z hz).1
  have e' := expansion h (hs z hz).2
  rw [show c'+d'-(z+shift c d c' d') = c+d-z by unfold shift; abel] at e'
  rw [eq_sub_of_add_eq e,eq_sub_of_add_eq e']
  simp only [Prod.fst_add,Prod.snd_add,v]
  abel

#print axioms decompose
end Cyclic.Orders.Joint.Response
end
