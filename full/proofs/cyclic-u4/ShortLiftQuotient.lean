import ShortLiftCompression
import ShortIndividualJoint

/-! Impose the cocycle identities exactly by projecting off the span
of their discrepancies. Scalar stability makes the error independent
of the heights of the rational coordinates in this span. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Cyclic.Short.Lift
open Cube
set_option autoImplicit false

variable {ι H V : Type} [AddCommGroup H] [AddCommGroup V] {d t M : ℕ}

theorem sum_near (B : Balls V) (f : ι → V) (hf : ∀ i, B.near t (f i)) (s : Finset ι) :
    B.near (s.card*t) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact B.zero _
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, sum_insert hi, add_mul, one_mul, add_comm (s.card*t)]
    exact B.triangle (hf i) ih

theorem discrepancy_cost (B : Balls V) (g : H → V) (s : ℤ) (u : H → H → V)
    (hu : ∀ a b, B.near t (s • defect g a b - u a b)) (a b c : H) :
    B.near (4*t) (u a b + u (a+b) c - (u a (b+c) + u b c)) := by
  have h := B.minus (B.triangle (hu a (b+c)) (hu b c)) (B.triangle (hu a b) (hu (a+b) c))
  have he : defect g a (b+c) + defect g b c = defect g a b + defect g (a+b) c := by
    simp only [defect, add_assoc]
    abel
  rw [sub_add_sub_comm,sub_add_sub_comm,← smul_add,← smul_add,he,sub_sub_sub_cancel_left] at h
  rwa [show 4*t = t+t+(t+t) by omega]

def discrepancy (w : H → H → Fin d → ℤ) (u : H × H × H) : Fin d → ℤ :=
  w u.1 u.2.1 + w (u.1+u.2.1) u.2.2 - (w u.1 (u.2.1+u.2.2) + w u.2.1 u.2.2)

theorem discrepancy_le (w : H → H → Fin d → ℤ) (hw : ∀ x y i, (w x y i).natAbs ≤ 1) :
    ∀ u i, (discrepancy w u i).natAbs ≤ 4 := by
  intro u i
  simp only [discrepancy,Pi.sub_apply,Pi.add_apply]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
    ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (hw _ _ _) (hw _ _ _)))
    ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (hw _ _ _) (hw _ _ _))))

theorem projected_cocycle (w : H → H → Fin d → ℤ) (p : Pivot (discrepancy w) M)
    (a b c : H) : p.proj *ᵥ w a b + p.proj *ᵥ w (a+b) c =
      p.proj *ᵥ w a (b+c) + p.proj *ᵥ w b c := by
  have h := p.proj_kills (a,b,c)
  simp only [discrepancy,Matrix.mulVec_sub,Matrix.mulVec_add,sub_eq_zero] at h
  exact h

variable [Module ℚ V]

theorem span_cost (B : Balls V) (hB : Stable B) (v : ι → Fin d → ℤ) (p : Pivot v M)
    (L : (Fin d → ℚ) →ₗ[ℚ] V) (h : ∀ i, B.near t (L (rat (v i)))) (x : Fin d → ℚ)
    (hx : x ∈ Submodule.span ℚ (Set.range fun i => rat (v i))) : B.near (d*t) (L x) := by
  rw [← p.span, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c,rfl⟩ := hx
  rw [map_sum]
  simp only [map_smul]
  have he := sum_near B (fun j => c j • L (rat (v (p.row j))))
    (fun j => hB _ (h _)) univ
  rw [card_univ,Fintype.card_fin] at he
  exact B.mono (Nat.mul_le_mul_right t p.le) he

theorem discrepancy_eval (w : H → H → Fin d → ℤ) (P : Fin d → V) (u : H × H × H) :
    let f := fun a b => ∑ i, w a b i • P i
    Fintype.linearCombination ℚ P (rat (discrepancy w u)) =
      f u.1 u.2.1 + f (u.1+u.2.1) u.2.2 - (f u.1 (u.2.1+u.2.2) + f u.2.1 u.2.2) := by
  simp only [Individual.evaluate_int, discrepancy, Pi.sub_apply, Pi.add_apply,
    sub_smul, add_smul, sum_sub_distrib, sum_add_distrib]

theorem project_eval {v : ι → Fin d → ℤ} (p : Pivot v M) (P : Fin d → V) (x : Fin d → ℤ) :
    Fintype.linearCombination ℚ P (p.project (rat x)) =
      ∑ i, (p.proj *ᵥ x) i • ((p.D : ℚ)⁻¹ • P i) := by
  rw [Pivot.project,LinearMap.smul_apply,← Individual.rat_mul,
    map_smul,Individual.evaluate_int,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

theorem project_error (B : Balls V) (hB : Stable B) (g : H → V) (s : ℤ)
    (P : Fin d → V) (w : H → H → Fin d → ℤ) (p : Pivot (discrepancy w) M)
    (h : ∀ a b, B.near t (s • defect g a b - ∑ i, w a b i • P i)) (a b : H) :
    B.near (t + d*(4*t)) (s • defect g a b -
      ∑ i, (p.proj *ᵥ w a b) i • ((p.D : ℚ)⁻¹ • P i)) := by
  let L := Fintype.linearCombination ℚ P
  have hc (u : H × H × H) : B.near (4*t) (L (rat (discrepancy w u))) := by
    unfold L
    rw [discrepancy_eval]
    exact discrepancy_cost B g s _ h _ _ _
  have he := span_cost B hB _ p L hc _ (p.residual_mem (rat (w a b)))
  rw [map_sub] at he
  unfold L at he
  rw [Individual.evaluate_int, project_eval] at he
  have he' := B.triangle (h a b) he
  rw [sub_add_sub_cancel] at he'
  exact he'

#print axioms discrepancy_cost
#print axioms projected_cocycle
#print axioms span_cost
#print axioms project_error

end Cyclic.Short.Lift
end
