import OrdersNearFourDefs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Complete the actual test rows by coordinate rows. The number of
coordinates needed is controlled directly by counting translates
in the original integer box. All inversion coefficients stay in the
unrestricted real readout. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Pivot
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false
variable {d m A t : ℕ}

def row (v : Fin d → ℤ) : Vec d := fun i => (v i : ℝ)

def axis (i : Fin d) : Vec d := Pi.single i 1

def space (T : Finset (Fin d → ℤ)) : Submodule ℝ (Vec d) :=
  Submodule.span ℝ (row '' (T : Set (Fin d → ℤ)))

lemma mem {T : Finset (Fin d → ℤ)} {v : Fin d → ℤ} (hv : v ∈ T) :
    row v ∈ space T := Submodule.subset_span ⟨v,hv,rfl⟩

lemma expansion (u : Vec d) : (∑ i, u i • axis i) = u := by
  funext j
  simp [axis,Finset.sum_apply,Pi.single_apply]

theorem complete (T : Finset (Fin d → ℤ)) :
    ∃ (m : ℕ) (a : Fin m → Fin d),
      LinearIndependent ℝ (fun j => (space T).mkQ (axis (a j))) ∧
      m ≤ d ∧ ∀ u : Vec d, ∃ b : Vec m, u - (∑ j, b j • axis (a j)) ∈ space T := by
  let W := space T
  let f : Fin d → Vec d ⧸ W := fun i => W.mkQ (axis i)
  obtain ⟨g,hg,hspan,hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range f)
  choose a ha using hg
  have he : g = fun i => f (a i) := funext (fun i => (ha i).symm)
  rw [he] at hspan hlin
  have hd : finrank ℝ (Submodule.span ℝ (Set.range f)) ≤ d := by
    simpa only [Fintype.card_fin] using! finrank_range_le_card (R := ℝ) f
  refine ⟨_,a,hlin,hd,?_⟩
  intro u
  have hh : W.mkQ u ∈ Submodule.span ℝ (Set.range fun i => f (a i)) := by
    rw [hspan,← expansion u,map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hh
  refine ⟨b,(Submodule.Quotient.mk_eq_zero W).mp ?_⟩
  change W.mkQ _ = 0
  rw [map_sub,map_sum]
  simp only [map_smul]
  exact sub_eq_zero.mpr hb.symm

lemma rows (T : Finset (Fin d → ℤ)) :
    ∃ l ≤ d, ∃ v : Fin l → Fin d → ℤ, (∀ i, v i ∈ T) ∧
      ∀ u ∈ space T, ∃ c : Vec l, ∑ i, c i • row (v i) = u := by
  obtain ⟨g,hg,hspan,hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (row '' (T : Set (Fin d → ℤ)))
  choose v hv hh using hg
  have he : g = fun i => row (v i) := funext fun i => (hh i).symm
  rw [he] at hspan
  refine ⟨finrank ℝ (space T),?_,v,hv,?_⟩
  · simpa only [Vec,finrank_pi,Fintype.card_fin] using (space T).finrank_le
  intro u hu
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
  exact hspan.ge hu

lemma eval_expansion {u : Vec d} {l : ℕ} {b : Vec m} {a : Fin m → Fin d}
    {c : Vec l} {v : Fin l → Fin d → ℤ}
    (hc : ∑ i, c i • row (v i) = u - (∑ j, b j • axis (a j))) (f : Vec d) :
    ∑ i, u i*f i = (∑ j, b j * f (a j)) + ∑ i, c i * ∑ j, (v i j:ℝ)*f j := by
  have he : u = (∑ j, b j • axis (a j)) + ∑ i, c i • row (v i) := by rw [hc];abel
  rw [he]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
    sum_mul,mul_assoc,row]
  congr 1
  · rw [sum_comm]
    simp [axis,Pi.single_apply]
  rw [sum_comm]
  simp only [mul_sum]

#print axioms complete
#print axioms rows
#print axioms eval_expansion
end Cyclic.Orders.NearFour.Exact.Pivot
end
