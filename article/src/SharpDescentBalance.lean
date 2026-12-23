import SharpDescentBalanceAction
import SharpDescentBalanceClosure
import SharpDescentBalanceApprox

/-!
# Vertical descent of the distribution theorem

An arbitrary continuous readout is uniformly approximable by a finite
linear combination of pure modes. Nonzero modes have zero Haar mean.
The zero mode is tested on a single lower model with the same period
and with the pullback of its test list.
-/
noncomputable section
namespace Cyclic.Sharp.Balance
open MeasureTheory Coord Vertical UnitAddTorus
open scoped ComplexConjugate
set_option autoImplicit false

variable {d k : ℕ} {G : Model d}

lemma char_neg_arg (l : Z d) (y : Torus d) : mFourier l (-y) = mFourier (-l) y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.neg_apply,fourier_apply,smul_neg,neg_smul]

lemma component_eval (hd : degree G k) (F : Regular.Readout G)
    (l : Z (count G k)) (x : G.Space) :
    component (orbitRead hd F) l x =
      ∫ t, mFourier l t * F (action G k t x) ∂haar (count G k) := by
  rw [component,ContinuousMap.integral_apply
    (weighted_integrable (orbitRead hd F) (mFourier l).continuous)]
  rfl

theorem component_pure (hd : degree G k) (F : Regular.Readout G) (l : Z (count G k)) :
    Pure G k (-l) (component (orbitRead hd F) l) := by
  intro b x
  rw [component_eval,component_eval,← integral_const_mul]
  conv_lhs => rw [← integral_add_right_eq_self (μ := haar (count G k)) _ (-Ext.torus b)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [action_left hd,neg_add_cancel_right,torus_char_add,char_neg_arg]
  ring

theorem distributed_of_lower (G : Model d) (hd : degree G k)
    (hlo : DegreeDistributed (k-1)) (hp : PureSmall G k) : Distributed G := by
  intro F
  change Accurate F
  apply Accurate.approx
  intro ε hε
  obtain ⟨W,c,hw⟩ := component_approx (orbitRead hd F) hε
  rw [orbitRead_zero] at hw
  refine ⟨_,?_,hw⟩
  exact Accurate.sum W _ (fun l _ =>
    (pure_accurate hd hlo hp (component_pure hd F l)).smul (c l))

theorem distributed_step (G : Model d) (_hk : 2 ≤ k) (hd : degree G k)
    (hlo : DegreeDistributed (k-1)) (hp : PureSmall G k) : Distributed G :=
  distributed_of_lower G hd hlo hp

theorem distributed_induction
    (h₁ : DegreeDistributed 1)
    (h₂ : ∀ {d} (G : Model d), degree G 2 → DegreeDistributed 1 → PureSmall G 2)
    (h₃ : ∀ {d} (G : Model d), degree G 3 → DegreeDistributed 2 → PureSmall G 3)
    {d : ℕ} (G : Model d) : Distributed G := by
  have hlow : DegreeDistributed 2 := fun H hH =>
    distributed_of_lower H hH h₁ (h₂ H hH h₁)
  exact distributed_of_lower G G.degree hlow (h₃ G G.degree hlow)

#print axioms component_pure
#print axioms distributed_step
#print axioms distributed_induction
#print axioms distributed_compact

end Cyclic.Sharp.Balance
