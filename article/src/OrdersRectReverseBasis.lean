import OrdersVariableDefs
import OrdersDescentNPUses
import ShortRows

/-! Low moments may have a separate cost certificate for each row.
Select a basis of actual rows and put the one pivot denominator in the
real readouts. This produces one integral box for every row, including
when the row span is zero. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Reverse
open Finset Short
open scoped Classical
set_option autoImplicit false

variable {H I : Type} {h d L : ℕ}

def read (F : Fin d → H → ℝ) (z : Fin d → ℤ) : H → ℝ :=
  fun x => ∑ i, (z i : ℝ) * F i x

def entry (L : ℕ) (P : Fin d → H → ℝ) (x : H) (v : ℝ) :=
  ∃ z : Fin d → ℤ, (∀ i, |z i| ≤ (2:ℤ)^L) ∧ v = read P z x

lemma nat_bound {x : ℤ} (hx : |x| ≤ (2:ℤ)^L) : x.natAbs ≤ 2^L := by
  rw [Int.abs_eq_natAbs] at hx
  exact_mod_cast hx

variable [AddCommGroup H]

lemma basis_box (hL : 2 ≤ L) (hd : d ≤ L) (F : Fin d → H → ℝ)
    (r : I → Fin d → ℤ) (hr : ∀ i j, |r i j| ≤ (2:ℤ)^L)
    (hc : ∀ i, (npBalls H h L).near L (read F (r i))) :
    ∃ b ≤ L*L, ∃ P : Fin b → H → ℝ, (∀ j, NP h L (P j)) ∧
      ∀ i x, entry (L^5+L) P x (read F (r i) x) := by
  have hn (i j) := nat_bound (hr i j)
  obtain ⟨p⟩ := exists_pivot r hn
  choose z G hz hg he using fun i : Fin p.k => npBalls_iff.mp (hc (p.row i))
  let e := (finProdFinEquiv : Fin p.k × Fin L ≃ Fin (p.k*L))
  let P := fun j => (p.D:ℝ)⁻¹ • G (e.symm j).1 (e.symm j).2
  have hD : (p.D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.D_pos.ne'
  refine ⟨p.k*L,Nat.mul_le_mul_right _ (p.le.trans hd),P,fun _ => (hg _ _).smul _,?_⟩
  intro i x
  let a := p.coeff (r i)
  have ha (j) : |a j| ≤ (2:ℤ)^(L^5) :=
    int_bound ((p.coeff_le _ (hn i) j).trans (bound_le hL hd le_rfl))
  let w : Fin p.k × Fin L → ℤ := fun j => a j.1 * z j.1 j.2 x
  refine ⟨w ∘ e.symm,fun j => ?_,?_⟩
  · simp only [Function.comp_apply,w,abs_mul,pow_add]
    exact mul_le_mul (ha _) (hz _ _ _) (abs_nonneg _) (by positivity)
  have hrx : rat (r i) ∈ Submodule.span ℚ (Set.range (fun q => rat (r q))) :=
    Submodule.subset_span ⟨i,rfl⟩
  have hrec : (p.D:ℝ) * read F (r i) x =
      ∑ j, (a j:ℝ) * read F (r (p.row j)) x := by
    simpa only [read,a,nsmul_eq_mul,zsmul_eq_mul] using
      p.reconstruct_list (fun j => F j x) (r i) hrx
  have eq : read P (w ∘ e.symm) x =
      ∑ j : Fin p.k × Fin L, (w j:ℝ) * ((p.D:ℝ)⁻¹ * G j.1 j.2 x) :=
    e.symm.sum_comp (fun j => (w j:ℝ) * ((p.D:ℝ)⁻¹ * G j.1 j.2 x))
  rw [eq,Fintype.sum_prod_type,← inv_mul_cancel_left₀ hD (read F (r i) x),hrec,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [he,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [w,Int.cast_mul]
  ring

#print axioms basis_box
end Cyclic.Orders.Agreement.Reverse
end
