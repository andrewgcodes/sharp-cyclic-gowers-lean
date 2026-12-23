import U3ShortCount
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Algebra.BigOperators.Fin

/-! Lift the quotient basis with centered representatives and adjoin
the shortest vector. Its first coordinate is controlled by the sum of
the absolute values of the other coordinates. -/

noncomputable section
namespace Cyclic.U3.Short
open Module Finset
set_option autoImplicit false
variable {ι : Type} {Λ : Submodule ℤ (ι → ℤ)} {r : ℕ}

def mass (b : Basis (Fin r) ℤ Λ) (x : Λ) : ℝ := ∑ i, |(b.repr x i : ℝ)|

lemma mass_nonneg (b : Basis (Fin r) ℤ Λ) (x : Λ) : 0 ≤ mass b x :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma coord_le_mass (b : Basis (Fin r) ℤ Λ) (x : Λ) (i : Fin r) :
    |(b.repr x i : ℝ)| ≤ mass b x :=
  single_le_sum (f := fun j => |(b.repr x j : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)

namespace Pivot
variable (p : Pivot Λ) (b : Basis (Fin r) ℤ p.image)

def family : Fin (r+1) → Λ := Fin.cons p.v (fun i => p.lift (b i))

theorem linear_comb (c : Fin (r+1) → ℤ) :
    ∑ i, c i • p.family b i = c 0 • p.v + ∑ i, c i.succ • p.lift (b i) := by
  rw [Fin.sum_univ_succ]
  simp only [family, Fin.cons_zero, Fin.cons_succ]

theorem project_sum (c : Fin r → ℤ) :
    p.project (∑ i, c i • p.lift (b i)) = ∑ i, c i • b i := by
  simp only [map_sum,map_smul,p.lift_eq]

theorem family_indep : LinearIndependent ℤ (p.family b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [p.linear_comb] at hc
  have h := congrArg p.project hc
  rw [map_add,map_smul,p.kill,smul_zero,zero_add,p.project_sum,map_zero] at h
  have hz := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => c i.succ) h
  have ht : ∀ i : Fin r, c i.succ = 0 := hz
  simp only [ht,zero_smul,sum_const_zero,add_zero] at hc
  have h₀ := congrArg (fun x : Λ => x.val p.e) hc
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,p.entry,
    Submodule.coe_zero,Pi.zero_apply] at h₀
  have hv : c 0 = 0 := (mul_eq_zero.mp h₀).resolve_right (Nat.cast_ne_zero.mpr p.pos.ne')
  exact Fin.cases hv ht

theorem family_span : ⊤ ≤ Submodule.span ℤ (Set.range (p.family b)) := by
  intro x _
  let c := fun i => b.repr (p.project x) i
  have h : p.project (x - ∑ i, c i • p.lift (b i)) = 0 := by
    rw [map_sub,p.project_sum,b.sum_repr,sub_self]
  obtain ⟨a,ha⟩ := p.kernel _ h
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨Fin.cons a c,?_⟩
  rw [p.linear_comb]
  simp only [Fin.cons_zero,Fin.cons_succ]
  exact (sub_eq_iff_eq_add.mp ha).symm

def basis : Basis (Fin (r+1)) ℤ Λ := Basis.mk (p.family_indep b) (p.family_span b)

theorem basis_sum (x : Λ) :
    (p.basis b).repr x 0 • p.v +
      ∑ i, (p.basis b).repr x i.succ • p.lift (b i) = x := by
  rw [← p.linear_comb]
  have he : ⇑(p.basis b) = p.family b := Basis.coe_mk _ _
  simpa only [he] using (p.basis b).sum_repr x

theorem tail (x : Λ) (i : Fin r) :
    (p.basis b).repr x i.succ = b.repr (p.project x) i := by
  have h := congrArg p.project (p.basis_sum b x)
  rw [map_add,map_smul,p.kill,smul_zero,zero_add,p.project_sum] at h
  have he := b.repr_sum_self (fun i => (p.basis b).repr x i.succ)
  rw [h] at he
  exact congrFun he.symm i

theorem mass_eq (x : Λ) :
    mass (p.basis b) x = |((p.basis b).repr x 0 : ℝ)| + mass b (p.project x) := by
  rw [mass,Fin.sum_univ_succ]
  simp only [p.tail,mass]

theorem eval_entry (x : Λ) :
    ((p.basis b).repr x 0 : ℝ) * p.len +
      ∑ i, (b.repr (p.project x) i : ℝ) * ((p.lift (b i)).val p.e : ℝ) = x.val p.e := by
  have h := congrArg (fun z : Λ => z.val p.e) (p.basis_sum b x)
  simp only [Submodule.coe_add,Submodule.coe_sum,Pi.add_apply, Finset.sum_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply,smul_eq_mul,p.entry,p.tail] at h
  exact_mod_cast h

theorem head_bound {x : Λ} {T : ℝ} (hx : Inside T x.val) :
    (p.len : ℝ) * |((p.basis b).repr x 0 : ℝ)| ≤ T + (p.len : ℝ)/2 * mass b (p.project x) := by
  have he := eq_sub_of_add_eq (p.eval_entry b x)
  rw [mul_comm,← abs_of_pos p.posR,← abs_mul,he,abs_of_pos p.posR]
  refine (abs_sub _ _).trans (add_le_add (hx p.e) ((abs_sum_le_sum_abs _ _).trans ?_))
  rw [mass,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (p.lift_bound _) (abs_nonneg _)

end Pivot
#print axioms Pivot.basis
#print axioms Pivot.tail
#print axioms Pivot.head_bound
end Cyclic.U3.Short
end
