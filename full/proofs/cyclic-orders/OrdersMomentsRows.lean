import OrdersMomentsArray
import ShortProjection
import Mathlib.Data.Nat.Choose.Bounds

/-! Remove the weak coefficient rows with the existing rectangular pivot.
Only actual retained discrepancy rows appear in the correction term. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d e B : ℕ} {H A V : Type} [AddCommGroup H] [AddCommGroup A] [AddCommGroup V]

abbrev Row (d : ℕ) := Fin d → ℤ

def discrepancy (e : ℕ) (i : Fin k) (p l r : Multi k → A) (α : Multi k) (b : ℕ) :=
  (α i).choose b • p α -
    ((if b = 0 then l α else 0) +
      (e - degree (Function.update α i b)).choose (α i - b) • r (Function.update α i b))

def Rows (e : ℕ) (a : Params k H → Multi k → Row d)
    (G : Fin k → Params k H → H → Prop) : Set (Row d) :=
  {w | ∃ i c t, G i c t ∧ ∃ α, degree α ≤ e ∧ ∃ b, b ≤ α i ∧
    discrepancy e i (a (grow i c t)) (a c) (a (tail i c t)) α b = w}

def rowBound (e B : ℕ) := 2^e * B + (B + 2^e * B)

def projectBound (e d B : ℕ) := d * (Short.bound d (rowBound e B) * B)

lemma coeff_term {x : Row d} (hx : ∀ j, (x j).natAbs ≤ B) {u : ℕ} (hu : u ≤ e) (v : ℕ)
    (j : Fin d) : ((u.choose v • x : Row d) j).natAbs ≤ 2^e * B := by
  simp only [Pi.smul_apply,nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul ((Nat.choose_le_two_pow u v).trans
    (Nat.pow_le_pow_right (by decide) hu)) (hx _)

lemma rows_bound {a : Params k H → Multi k → Row d} {G : Fin k → Params k H → H → Prop}
    (ha : ∀ c α, degree α ≤ e → ∀ j, (a c α j).natAbs ≤ B)
    (w : Rows e a G) (j : Fin d) : (w.1 j).natAbs ≤ rowBound e B := by
  obtain ⟨w,i,c,t,_,α,hα,b,hb,rfl⟩ := w
  have hβ : degree (Function.update α i b) ≤ e := by
    have := degree_update α i b
    omega
  simp only [discrepancy,Pi.sub_apply,Pi.add_apply]
  refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
    (coeff_term (ha _ _ hα) ((degree_at _ _).trans hα) _ _) ?_)
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_
    (coeff_term (ha _ _ hβ) (Nat.sub_le _ _) _ _))
  split
  · exact ha _ _ hα _
  · simp

lemma kill_split {i : Fin k} {p l r : Multi k → A} (L : A →+ V)
    (h : ∀ α, degree α ≤ e → ∀ b, b ≤ α i → L (discrepancy e i p l r α b) = 0) :
    splitCoeff e i (L ∘ p) (L ∘ l) (L ∘ r) := by
  intro α hα b hb
  have h₁ := h α hα b hb
  simp only [discrepancy,map_sub,map_add,map_nsmul,sub_eq_zero] at h₁
  by_cases he : b = 0 <;> simpa only [Function.comp_apply,he,if_true,if_false,map_zero] using h₁

structure Removal (e B : ℕ) (S : Set (Row d)) where
  rank : ℕ
  rank_le : rank ≤ d
  basis : Fin rank → S
  D : ℕ
  positive : 0 < D
  height : D ≤ Short.height d (rowBound e B)
  L : Row d →+ Row d
  coeff : Row d → Fin rank → ℤ
  kills : ∀ x ∈ S, L x = 0
  size : ∀ x, (∀ j, (x j).natAbs ≤ B) → ∀ j, (L x j).natAbs ≤ projectBound e d B
  small : ∀ x, (∀ j, (x j).natAbs ≤ B) → ∀ i,
    (coeff x i).natAbs ≤ d * (B * Short.height d (rowBound e B))
  split : ∀ x, (D : ℤ) • x = L x + ∑ i, coeff x i • (basis i).1

theorem remove {a : Params k H → Multi k → Row d} (G : Fin k → Params k H → H → Prop)
    (ha : ∀ c α, degree α ≤ e → ∀ j, (a c α j).natAbs ≤ B) :
    Nonempty (Removal e B (Rows e a G)) := by
  let S := Rows e a G
  obtain ⟨p⟩ := Short.exists_pivot (fun w : S => w.1) (rows_bound ha (G := G))
  refine ⟨⟨p.k,p.le,p.row,p.D,p.D_pos,p.D_le,p.proj.mulVecLin.toAddMonoidHom,p.coeff,
    fun x hx => p.proj_kills ⟨x,hx⟩,fun x hx j => p.proj_vec_le x hx j,
    fun x hx i => p.coeff_le_of x hx i,?_⟩⟩
  intro x
  change _ = p.proj.mulVec x + _
  rw [p.proj_mulVec,Matrix.vecMul_eq_sum]
  exact (sub_add_cancel _ _).symm

lemma Removal.formal [Fintype H] {a : Params k H → Multi k → Row d}
    {G : Fin k → Params k H → H → Prop} {η : ℝ} (D : Removal e B (Rows e a G))
    (hg : ∀ i, pr (fun z : Params k H × H => ¬G i z.1 z.2) ≤ η) :
    Formal e (fun c => D.L ∘ a c) η := by
  intro i
  refine (pr_mono ?_).trans (hg i)
  intro z hz hG
  apply hz
  apply kill_split
  intro α hα b hb
  exact D.kills _ ⟨i,z.1,z.2,hG,α,hα,b,hb,rfl⟩

#print axioms remove
#print axioms Removal.formal
end Cyclic.Orders.Moments
end
