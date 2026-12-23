import SharpControlRational
import SharpCoordSparse
import SharpDenomSparse

/-!
# Split data for the sparse embedding

The horizontal coordinates may be rational changes of basis. Central
coordinates may additionally contain polynomial corrections of their
respective weighted degrees. Only the multiplication law inside the
passive subgroup and one-sided detection of integrality are stipulated.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse
set_option autoImplicit false
variable {d : ℕ} {G : Model d}

/-- Positive-degree weighted polynomials with rational coefficients. -/
inductive Weighted (w : Fin d → ℕ) : ℕ → (Vec d → ℝ) → Prop
  | zero {k} : Weighted w k (fun _ => 0)
  | coord (i : Fin d) : Weighted w (w i) (fun g => g i)
  | add {k f h} (hf : Weighted w k f) (hh : Weighted w k h) :
      Weighted w k (fun g => f g + h g)
  | scale {k f} (c : ℚ) (hf : Weighted w k f) : Weighted w k (fun g => c * f g)
  | mul {k l f h} (hf : Weighted w k f) (hh : Weighted w l h) :
      Weighted w (k+l) (fun g => f g * h g)
  | mono {k l f} (h : k ≤ l) (hf : Weighted w k f) : Weighted w l f

namespace Weighted
variable {k l : ℕ}
variable {w : Fin d → ℕ} {f : Vec d → ℝ}

lemma sum {α : Type} {s : Finset α} {p : α → Vec d → ℝ}
    (h : ∀ i ∈ s, Weighted w k (p i)) :
    Weighted w k (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Weighted.zero (w := w) (k := k))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Rational rows supported in the allowed layers are sufficient. -/
lemma row (a : Fin d → ℚ) (hw : ∀ i, a i ≠ 0 → w i ≤ k) :
    Weighted w k (fun g => ∑ i, (a i : ℝ) * g i) := by
  apply sum (p := fun i g => (a i : ℝ)*g i)
  intro i _
  by_cases hi : a i = 0
  · simp only [hi,Rat.cast_zero,zero_mul]; exact .zero
  exact .scale (a i) (.mono (hw i hi) (.coord i))

lemma continuous (h : Weighted w k f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | coord i => exact continuous_apply i
  | add _ _ ih ig => exact ih.add ig
  | scale _ _ ih => exact continuous_const.mul ih
  | mul _ _ ih ig => exact ih.mul ig
  | mono _ _ ih => exact ih

lemma rational (h : Weighted w k f) {g : Vec d} (hg : RatVec g) : ∃ a : ℚ, f g = a := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | coord i => exact hg i
  | add _ _ ih ig =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ig
    exact ⟨a+b,by simp [ha,hb]⟩
  | scale c _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨c*a,by simp [ha]⟩
  | mul _ _ ih ig =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ig
    exact ⟨a*b,by simp [ha,hb]⟩
  | mono _ _ ih => exact ih

lemma vanish (h : Weighted G.w k f) {g : Vec d} (hg : G.level l g) (hk : k < l) : f g = 0 := by
  induction h with
  | zero => rfl
  | coord i => exact hg i hk
  | add _ _ ih ig => simp only [ih hk,ig hk,add_zero]
  | scale _ _ ih => simp only [ih hk,mul_zero]
  | mul _ _ ih _ => simp only [ih (by omega),zero_mul]
  | mono _ _ ih => exact ih (by omega)

lemma horizontal (h : Weighted G.w k f) (hk : k ≤ 1) (g h' : Vec d) :
    f (G.mul g h') = f g + f h' := by
  induction h with
  | zero => simp
  | coord i => exact G.mul_low (G.level_one _) (G.level_one _) i (by omega)
  | add _ _ ih ig => simp only [ih hk,ig hk];ring
  | scale _ _ ih => simp only [ih hk,mul_add]
  | @mul a b f h hf hh _ _ =>
    by_cases ha : a = 0
    · have hv (y) := hf.vanish (G.level_one y) (by omega)
      simp only [hv,zero_mul,add_zero]
    have hv (y) := hh.vanish (G.level_one y) (by omega)
    simp only [hv,mul_zero,add_zero]
  | mono _ _ ih => exact ih (by omega)

end Weighted

/-- Splitting the active quotient by an integral linear section. The
identities on that section hold on all real points. A dummy top direction
with value identically zero is allowed. -/
structure Split (G : Model d) (r : ℕ) {ι κ : Type} [Fintype κ] [DecidableEq ι]
    (τ : ι) (C : ι → Matrix κ κ ℚ) where
  a : Vec d → Vec r
  x : Vec d → κ → ℝ
  v : Vec d → ι → ℝ
  sec : Vec r →ₗ[ℝ] Vec d
  a_deg : ∀ i, Weighted G.w 1 (fun g => a g i)
  x_deg : ∀ i, Weighted G.w 1 (fun g => x g i)
  v_deg : ∀ i, Weighted G.w (Shift.centerWt τ i) (fun g => v g i)
  a_sec : ∀ u, a (sec u) = u
  x_sec : ∀ u, x (sec u) = 0
  sec_int : ∀ u, integral u → integral (sec u)
  passive : ∀ g h, a g = 0 → a h = 0 → ∀ i,
    v (G.mul g h) i = v g i + v h i + rationalBil (C i) (x g) (x h)
  detect : ∀ g, a g = 0 → (∀ j, Whole (x g j)) → (∀ i, Whole (v g i)) → integral g

#print axioms Weighted.horizontal
#print axioms Weighted.row
end Cyclic.Sharp.Transfer
