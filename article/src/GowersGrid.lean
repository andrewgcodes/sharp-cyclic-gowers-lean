import GowersCS

/-!
An affine cube can be specified by the equations between each edge and the
parallel edge at the base. No division in the ambient group is required.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

open scoped Classical

abbrev Corners (d : ℕ) (A : Type) := Finset (Fin d) → A

def Affine {A : Type} [Add A] (z : Corners d A) : Prop :=
  ∀ (w : Finset (Fin d)) (i : Fin d), i ∉ w → z (insert i w) + z ∅ = z w + z {i}

abbrev Grid (d : ℕ) {A : Type} [Add A] (P : A → Prop) :=
  {z : Corners d A // Affine z ∧ ∀ w, P (z w)}

def weight {A : Type} (f : A → ℂ) (z : Corners d A) : ℂ :=
  ∏ w, twist w.card (f (z w))

section
omit [Fintype H]

theorem vertex_affine (h : Fin d → H) (x : H) : Affine (vertex h x) := by
  intro w i hi
  rw [vertex_insert _ _ hi, vertex_empty, vertex_singleton]
  unfold vertex
  abel

theorem Affine.recover {z : Corners d H} (hz : Affine z) :
    vertex (fun i => z {i} - z ∅) (z ∅) = z := by
  funext w
  induction w using Finset.induction_on with
  | empty => exact vertex_empty _ _
  | @insert i w hi ih =>
    apply add_right_cancel (b := z ∅)
    rw [hz w i hi, ← ih, vertex_insert _ _ hi]
    unfold vertex
    abel

theorem affine_iff {z : Corners d H} :
    Affine z ↔ ∃! p : (Fin d → H) × H, vertex p.1 p.2 = z := by
  constructor
  · intro hz
    refine ⟨((fun i => z {i} - z ∅), z ∅), hz.recover, ?_⟩
    rintro ⟨h,x⟩ he
    subst z
    simp only [vertex_empty, vertex_singleton, add_sub_cancel_left]
  · rintro ⟨p, rfl, _⟩
    exact vertex_affine _ _

def gridEquiv (d : ℕ) (P : H → Prop) :
    {p : (Fin d → H) × H // ∀ w, P (vertex p.1 p.2 w)} ≃ Grid d P where
  toFun p := ⟨vertex p.val.1 p.val.2, vertex_affine _ _, p.property⟩
  invFun z := ⟨((fun i => z.val {i} - z.val ∅), z.val ∅), by
    dsimp only
    rw [z.property.1.recover]
    exact z.property.2⟩
  left_inv p := by
    apply Subtype.ext
    simp only [vertex_empty, vertex_singleton, add_sub_cancel_left]
  right_inv z := Subtype.ext z.property.1.recover

end

theorem weight_zero {A : Type} {f : A → ℂ} {z : Corners d A} (w : Finset (Fin d))
    (h : f (z w) = 0) : weight f z = 0 :=
  prod_eq_zero (mem_univ w) (by simp [h])

theorem sum_grid (d : ℕ) (P : H → Prop) (f : H → ℂ) (hf : ∀ x, f x ≠ 0 → P x) :
    (∑ p : (Fin d → H) × H, cube (fun _ => f) p.1 p.2) =
    ∑ z : Grid d P, weight f z.val := by
  let T := fun p : (Fin d → H) × H => ∀ w, P (vertex p.1 p.2 w)
  have he (p : (Fin d → H) × H) (_ : p ∈ univ) (hp : cube (fun _ => f) p.1 p.2 ≠ 0) : T p := by
    intro w
    apply hf
    exact fun h => hp (weight_zero w h)
  rw [← sum_filter_of_ne he, sum_subtype (p := T) _ (by simp)]
  exact Fintype.sum_equiv (gridEquiv d P) _ _ (fun _ => rfl)

theorem mixed_grid (d : ℕ) (P : H → Prop) (f : H → ℂ) (hf : ∀ x, f x ≠ 0 → P x) :
    mixed (fun _ : Finset (Fin d) => f) =
    (∑ z : Grid d P, weight f z.val) / (Fintype.card H : ℂ)^(d+1) := by
  rw [← sum_grid d P f hf]
  have hc : (Fintype.card H : ℂ)^(d+1) = ↑(Fintype.card ((Fin d → H) × H)) := by
    simp [pow_succ]
  rw [hc, ← Fintype.expect_eq_sum_div_card, expect_prod]
  rfl

/-- Integer affine cubes with all vertices in the half-open interval [0,L). -/
abbrev Block (d L : ℕ) :=
  {z : Corners d (Fin L) // Affine (fun w => (z w).val)}

def cubeCount (d L : ℕ) : ℕ := Fintype.card (Block d L)

theorem block_integer (d L : ℕ) (z : Corners d (Fin L)) :
    Affine (fun w => (z w).val) ↔
    ∃! p : (Fin d → ℤ) × ℤ, vertex p.1 p.2 = fun w => ((z w).val : ℤ) := by
  rw [← affine_iff]
  simp only [Affine, ← Nat.cast_add, Nat.cast_inj]

#print axioms mixed_grid
#print axioms block_integer

/-- Nonnegative base and increments below ceil(L/5) give distinct cubes. -/
def blockBox (L : ℕ) (p : (Fin 4 → Fin ((L+4)/5)) × Fin ((L+4)/5)) :
    Block 4 L := by
  let z := fun w : Finset (Fin 4) => p.2.val + ∑ i ∈ w, (p.1 i).val
  have h (w : Finset (Fin 4)) : z w < L := by
    have hn := p.2.isLt
    have hw : w.card ≤ 4 := by simpa using card_le_univ w
    have hs : (∑ i ∈ w, (p.1 i).val) ≤ 4 * (((L+4)/5)-1) := by
      apply le_trans (sum_le_card_nsmul w _ (((L+4)/5)-1) ?_)
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ hw
      · intro i _
        have ht := (p.1 i).isLt
        omega
    unfold z
    omega
  refine ⟨fun w => ⟨z w, h w⟩, ?_⟩
  intro w i hi
  simp only [z, sum_insert hi, sum_empty, sum_singleton]
  omega

theorem blockBox_injective (L : ℕ) : Function.Injective (blockBox L) := by
  intro p q he
  have ht (w : Finset (Fin 4)) :
      p.2.val + (∑ i ∈ w, (p.1 i).val) = q.2.val + (∑ i ∈ w, (q.1 i).val) :=
    congrArg (fun z : Block 4 L => (z.val w).val) he
  have h0 : p.2.val = q.2.val := by simpa using ht ∅
  refine Prod.ext ?_ (Fin.ext h0)
  funext i
  apply Fin.ext
  simpa [h0] using ht {i}

theorem cubeCount_lower (L : ℕ) : ((L : ℝ) / 5) ^ 5 ≤ (cubeCount 4 L : ℝ) := by
  have hb : ((L+4)/5)^5 ≤ cubeCount 4 L := by
    simpa [cubeCount, show (5:ℕ) = 4+1 by rfl, pow_succ _ 4] using
      Fintype.card_le_of_injective _ (blockBox_injective L)
  apply le_trans _ (Nat.cast_le.mpr hb)
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5)]
  exact_mod_cast (show L ≤ (L+4)/5*5 by omega)

#print axioms cubeCount_lower
end Cyclic.Gowers
