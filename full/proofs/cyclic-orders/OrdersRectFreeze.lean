import OrdersRectPrefix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Freeze three offsets, three fresh partners and one total by a single
uniform change of variables. The output quotient has only four charges. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Ordered Module
open Cube (pr)
set_option autoImplicit false

variable {H V X : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]

def fixBox (u : H) (s : Samples H) (a b : H) : Box H :=
  ((a,b,u-a-b),(a+s.1.1,s.1.2),(b+s.2.1.1,s.2.1.2),(u-a-b+s.2.2.1,s.2.2.2))

def unfreeze : (H × Samples H) × X × H × H ≃ X × Box H where
  toFun z := (z.2.1,fixBox z.1.1 z.1.2 z.2.2.1 z.2.2.2)
  invFun z :=
    let t := z.2.1
    let s := z.2.2
    ((t.2.2+t.2.1+t.1,(s.1.1-t.1,s.1.2),(s.2.1.1-t.2.1,s.2.1.2),(s.2.2.1-t.2.2,s.2.2.2)),
      z.1,t.1,t.2.1)
  left_inv := by
    rintro ⟨⟨u,⟨a',b'⟩,⟨b'',c'⟩,c'',a''⟩,p,a,b⟩
    simp [fixBox]
  right_inv := by
    rintro ⟨p,⟨a,b,c⟩,⟨a',b'⟩,⟨b'',c'⟩,c'',a''⟩
    simp [fixBox]

lemma freeze [Fintype H] [Fintype X] [Nonempty X]
    {P : X × Box H → Prop} {δ : ℝ} (hp : δ ≤ pr P) :
    ∃ (u : H) (s : Samples H),
      δ ≤ pr (fun z : X × H × H => P (z.1,fixBox u s z.2.1 z.2.2)) := by
  rw [← pr_bij unfreeze P] at hp
  obtain ⟨⟨u,s⟩,h⟩ := choose_fibre hp
  exact ⟨u,s,h⟩

variable [FiniteDimensional ℚ V]
theorem pay_four (W : H → Submodule ℚ V) {d : ℕ} (hW : ∀ u, finrank ℚ (W u) ≤ d)
    (u : H) (s : Samples H) :
    ∃ L : V →ₗ[ℚ] V, finrank ℚ (LinearMap.range (LinearMap.id-L)) ≤ 4*d ∧
    W u ≤ L.ker ∧ W (u+s.1.1) ≤ L.ker ∧ W (u+s.2.1.1) ≤ L.ker ∧ W (u+s.2.2.1) ≤ L.ker := by
  let W₁ := W (u+s.1.1)
  let W₂ := W (u+s.2.1.1)
  let W₃ := W (u+s.2.2.1)
  let S := W u ⊔ W₁ ⊔ W₂ ⊔ W₃
  let L := LinearMap.id - proj S
  have hs : S ≤ L.ker := by
    intro v hv
    rw [LinearMap.mem_ker,show L = LinearMap.id - proj S from rfl,LinearMap.sub_apply,LinearMap.id_apply,
      proj_eq S hv,sub_self]
  have hr : LinearMap.range (LinearMap.id - L) ≤ S := by
    rw [show L = LinearMap.id - proj S from rfl,sub_sub_cancel]
    rintro _ ⟨x,rfl⟩
    exact proj_mem S x
  refine ⟨L,(Submodule.finrank_mono hr).trans ?_,
    le_sup_left.trans (le_sup_left.trans (le_sup_left.trans hs)),
    le_sup_right.trans (le_sup_left.trans (le_sup_left.trans hs)),
    le_sup_right.trans (le_sup_left.trans hs),le_sup_right.trans hs⟩
  have h₁ : finrank ℚ (W₁) ≤ d := hW _
  have h₂ : finrank ℚ (W₂) ≤ d := hW _
  have h₃ : finrank ℚ (W₃) ≤ d := hW _
  have h₀ := hW u
  have ha := Submodule.finrank_add_le_finrank_add_finrank (W u) W₁
  have hb := Submodule.finrank_add_le_finrank_add_finrank (W u ⊔ W₁) W₂
  have hc := Submodule.finrank_add_le_finrank_add_finrank (W u ⊔ W₁ ⊔ W₂) W₃
  unfold S
  omega

#print axioms pay_four
#print axioms freeze
end Cyclic.Orders.Rect
end
