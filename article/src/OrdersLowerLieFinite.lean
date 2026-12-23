import OrdersLowerLieRigidity

/-! Uniform conversion between the two height conventions. The
finitely many choices of weight and structure constants determine
the whole model, so the conversion does not involve orbit data. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

theorem finite_lie_models (d k M : ℕ) :
    Set.Finite {G : Model d | G.step ≤ k ∧ G.Rationality M} := by
  let X := {G : Model d | G.step ≤ k ∧ G.Rationality M}
  let step : X → Fin (k+1) := fun g => ⟨g.val.step,Nat.lt_succ_of_le g.property.1⟩
  let w : X → Fin d → Fin (k+1) := fun g i =>
    ⟨g.val.w i,Nat.lt_succ_of_le ((g.val.degree i).trans g.property.1)⟩
  have h (g : X) (i j t : Fin d) : ∃ z : Set.Icc (-(M:ℤ)) (M:ℤ) × Fin (M+1),
      g.val.bracket i j t = (z.1.val:ℝ) / z.2.val := by
    obtain ⟨q,hq,hn,hd⟩ := g.property.2 i j t
    have hn' : |q.num| ≤ (M:ℤ) := by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.mpr hn
    exact ⟨(⟨q.num,abs_le.mp hn'⟩,⟨q.den,Nat.lt_succ_of_le hd⟩),hq.trans (Rat.cast_def q)⟩
  choose c hc using h
  have hinj : Function.Injective (fun g : X => (step g,w g,c g)) := by
    intro a b he
    obtain ⟨hs,h⟩ := Prod.mk.inj he
    obtain ⟨hw,hh⟩ := Prod.mk.inj h
    apply Subtype.ext
    apply Lie.model_ext (congrArg Fin.val hs)
    · exact funext fun i => congrArg Fin.val (congrFun hw i)
    funext i j t
    rw [hc,hc,hh]
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

def heightBound {d : ℕ} (G : Model d) : ℕ :=
  univ.sup fun i => univ.sup fun j => univ.sup fun t => ⌈|G.comm (axis i 1) (axis j 1) t|⌉₊

lemma heightBound_spec {d : ℕ} (G : Model d) : G.PresentationHeight (heightBound G) := by
  intro i j t
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  unfold heightBound
  apply le_sup_of_le (mem_univ i)
  apply le_sup_of_le (mem_univ j)
  exact le_sup (f := fun k => ⌈|G.comm (axis i 1) (axis j 1) k|⌉₊) (mem_univ t)

theorem presentation_bound (D k M : ℕ) :
    ∃ B : ℕ, ∀ {d : ℕ}, d < D → ∀ G : Model d, G.step ≤ k → G.Rationality M →
      G.PresentationHeight B := by
  let S (d : ℕ) := (finite_lie_models d k M).toFinset
  let B (i : Fin D) := (S i.val).sup heightBound
  refine ⟨univ.sup B,?_⟩
  intro d hd G hs hG i j t
  refine (heightBound_spec G i j t).trans (Nat.cast_le.mpr ?_)
  apply le_sup_of_le (f := B) (mem_univ (⟨d,hd⟩ : Fin D))
  exact le_sup (f := heightBound) ((finite_lie_models d k M).mem_toFinset.mpr ⟨hs,hG⟩)

#print axioms finite_lie_models
#print axioms presentation_bound
end Cyclic.Orders.Nil.Lower
end
