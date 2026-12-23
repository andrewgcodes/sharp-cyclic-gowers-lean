import OrdersDenomFillingLift
import ShortLiftQuotient

/-! The lifted vertices carry a single-valued scalar primitive on
the original vertex set. Applying a linear functional to the formal
point equation cancels its differences. Stability removes the sizes
of the rational coefficients from the error budget. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Moments
open scoped Classical BigOperators
set_option autoImplicit false
variable {k u t a b p d N D : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]

namespace Filling

variable {Y : Type} [AddCommGroup Y]

def formal (c : Params k H) : H → ℚ :=
  alt (fun w => (Pi.single (slot w c) 1 : H → ℚ))

theorem evaluate [Fintype H] (f : H → V) (c : Params k H) :
    Fintype.linearCombination ℚ f (formal c) = alt (fun w => f (slot w c)) := by
  have he (x : H) : Fintype.linearCombination ℚ f (Pi.single x 1) = f x := by
    simp [Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  unfold formal alt
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_zsmul,he]

theorem cancel [Fintype H] (c : Fin u → Params k H) (g : Fin u → Params k Y)
    (h : ∀ v w, value c v = value c w → value g v = value g w)
    (q : Fin u → ℚ) (hq : ∑ i, q i • formal (c i) = 0) (f : Y → V) :
    ∑ i, q i • alt (fun w => f (slot w (g i))) = 0 := by
  have ht : Function.FactorsThrough (f ∘ value g) (value c) :=
    fun _ _ he => congrArg f (h _ _ he)
  obtain ⟨v,hv⟩ := (Function.factorsThrough_iff _).mp ht
  have he (i : Fin u) (w : Word k) : f (slot w (g i)) = v (slot w (c i)) :=
    congrFun hv (i,w)
  have hh := congrArg (Fintype.linearCombination ℚ v) hq
  rw [map_sum,map_zero] at hh
  simp only [map_smul,evaluate] at hh
  simp_rw [he]
  exact hh

omit [Module ℚ V] in
theorem cochain_pull (B : Balls V) (R : Params k H → V) (L : Y →+ H)
    (hs : ∀ i c y, B.near D (R (grow i c y) - R c - R (tail i c y)))
    (hp : ∀ (σ : Equiv.Perm (Fin k)) c, B.near D (R (c.1 ∘ σ,c.2) - R c)) :
    let U := R ∘ mapCube L
    (∀ i c y, B.near D (U (grow i c y) - U c - U (tail i c y))) ∧
    (∀ (σ : Equiv.Perm (Fin k)) c, B.near D (U (c.1 ∘ σ,c.2) - U c)) := by
  constructor
  · intro i c y
    simp only [Function.comp_apply,map_grow,map_tail]
    exact hs _ _ _
  · exact fun σ c => hp σ (mapCube L c)

theorem sum_cost [Fintype H] (B : Balls V) (hb : Short.Lift.Stable B)
    (R : Params k H → V) (c : Fin u → Params k H) (g : Fin u → Params k Y)
    (h : ∀ v w, value c v = value c w → value g v = value g w)
    (q : Fin u → ℚ) (hq : ∑ i, q i • formal (c i) = 0) (f : Y → V)
    (he : ∀ i, B.near D (R (c i) - alt (fun w => f (slot w (g i))))) :
    B.near (u*D) (∑ i, q i • R (c i)) := by
  have hh := Short.Lift.sum_near B (fun i => q i •
    (R (c i) - alt (fun w => f (slot w (g i))))) (fun i => hb _ (he i)) univ
  simpa only [card_univ,Fintype.card_fin,smul_sub,sum_sub_distrib,cancel c g h q hq f,
    sub_zero] using hh

#print axioms cancel
#print axioms sum_cost
end Filling
end Cyclic.Orders.Agreement
end
