import OrdersCoordFiniteRigidity

/-! At fixed dimension and step, each presentation of bounded height
is encoded by finitely many weights and bounded integral coordinates
of the basic commutators. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open scoped Classical
set_option autoImplicit false

theorem finite_models (d k M : ℕ) :
    Set.Finite {G : Model d | G.step = k ∧ G.PresentationHeight M} := by
  let X := {G : Model d | G.step = k ∧ G.PresentationHeight M}
  let w : X → Fin d → Fin (k+1) := fun g i =>
    ⟨g.val.w i,Nat.lt_succ_of_le ((g.val.degree i).trans_eq g.property.1)⟩
  have h (g : X) (i j t : Fin d) : ∃ z : Set.Icc (-(M:ℤ)) (M:ℤ),
      g.val.comm (axis i 1) (axis j 1) t = (z.val:ℝ) := by
    obtain ⟨z,hz⟩ := g.val.comm_integral i j t
    have hb : |g.val.comm (axis i 1) (axis j 1) t| ≤ (M:ℝ) := g.property.2 i j t
    rw [hz,abs_le] at hb
    have hr : -(M:ℤ) ≤ z ∧ z ≤ (M:ℤ) := by exact_mod_cast hb
    exact ⟨⟨z,hr⟩,hz⟩
  choose c hc using h
  have hinj : Function.Injective (fun g : X => (w g,c g)) := by
    intro a b he
    obtain ⟨hw,hh⟩ := Prod.mk.inj he
    apply Subtype.ext
    apply Rigidity.model_ext (a.property.1.trans b.property.1.symm)
    · exact funext fun i => congrArg Fin.val (congrFun hw i)
    intro i j
    funext t
    rw [hc,hc,hh]
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

#print axioms Rigidity.mul_ext
#print axioms Rigidity.model_ext
#print axioms finite_models
end Cyclic.Orders.Nil.Lower
