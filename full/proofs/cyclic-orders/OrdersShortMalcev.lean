import OrdersMalcevDefs
import Mathlib.Tactic.Group

/-! Polynomial maps for an arbitrary collection of weighted directions.
The generated filtration records the cost of commutators. Its closure
under a single shift then gives the assertion for all iterated shifts. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Directions
open scoped commutatorElement
set_option autoImplicit false
variable {H X I : Type} [Group H] {d n m r : ℕ}
variable {T : Directions X I} {P : Frame d H} {f g u v : X → H}

inductive Build (T : Directions X I) (P : Frame d H) : ℕ → (X → H) → Prop
  | base {n : ℕ} {f : X → H} (h : T.Poly P n f) : Build T P n f
  | mul {n : ℕ} {f g : X → H} (hf : Build T P n f) (hg : Build T P n g) : Build T P n (f*g)
  | inv {n : ℕ} {f : X → H} (hf : Build T P n f) : Build T P n f⁻¹
  | comm {n m : ℕ} {f g : X → H} (hf : Build T P n f) (hg : Build T P m g) : Build T P (n+m) ⁅f,g⁆
  | lower {n m : ℕ} {f : X → H} (hf : Build T P n f) (h : m ≤ n) : Build T P m f

namespace Build

lemma value (hf : T.Build P n f) (x : X) : f x ∈ P.layer n := by
  induction hf with
  | base h => simpa only [iter,cost,List.map_nil,List.sum_nil,Nat.add_zero] using h [] x
  | mul _ _ ih ig => exact Subgroup.mul_mem _ ih ig
  | inv _ ih => exact Subgroup.inv_mem _ ih
  | comm _ _ ih ig => exact P.comm ih ig
  | lower _ h ih => exact P.decreasing h ih

lemma conj (hf : T.Build P n f) (hg : T.Build P m g) : T.Build P m (f*g*f⁻¹) := by
  have h := ((hf.comm hg).lower (Nat.le_add_left m n)).mul hg
  rwa [commutatorElement_def,inv_mul_cancel_right] at h

private lemma change_left (hf : T.Build P n f) (hg : T.Build P m g)
    (hu : T.Build P (n+r) u) : T.Build P (n+m+r) (⁅u*f,g⁆ * ⁅f,g⁆⁻¹) := by
  have h₁ := (hu.comm (hf.comm hg)).lower (by omega : n+m+r ≤ n+r+(n+m))
  have h₂ := (hf.comm hg).conj ((hu.comm hg).lower (by omega : n+m+r ≤ n+r+m))
  convert h₁.mul h₂ using 1
  simp only [commutatorElement_def]
  group

private lemma change_right (hf : T.Build P n f) (hg : T.Build P m g)
    (hv : T.Build P (m+r) v) : T.Build P (n+m+r) (⁅f,v*g⁆ * ⁅f,g⁆⁻¹) := by
  have h₁ := (hf.comm hv).lower (by omega : n+m+r ≤ n+(m+r))
  have h₂ := (hv.comm (hf.comm hg)).lower (by omega : n+m+r ≤ m+r+(n+m))
  convert h₁.mul h₂ using 1
  simp only [commutatorElement_def]
  group

lemma change (hf : T.Build P n f) (hg : T.Build P m g)
    (hu : T.Build P (n+r) u) (hv : T.Build P (m+r) v) :
    T.Build P (n+m+r) (⁅u*f,v*g⁆ * ⁅f,g⁆⁻¹) := by
  have h₁ := change_left hf ((hv.lower (Nat.le_add_right m r)).mul hg) hu
  have h₂ := change_right hf hg hv
  simpa only [mul_assoc,inv_mul_cancel_left] using h₁.mul h₂

lemma shift (hf : T.Build P n f) (i : I) :
    T.Build P (n+T.wt i) (T.shift i f) := by
  induction hf with
  | base h =>
    apply base
    intro l x
    simpa only [cost,List.map_cons,List.sum_cons,iter,Nat.add_assoc] using h (i::l) x
  | @mul n f g hf hg ih ig =>
    convert ih.mul (hf.conj ig) using 1
    funext x
    simp only [Directions.shift,Pi.mul_apply,Pi.inv_apply]
    group
  | @inv n f hf ih =>
    convert hf.inv.conj ih.inv using 1
    funext x
    simp only [Directions.shift,Pi.mul_apply,Pi.inv_apply]
    group
  | @comm n m f g hf hg ih ig =>
    convert hf.change hg ih ig using 1
    funext x
    simp only [Directions.shift,commutatorElement_def,Pi.mul_apply,Pi.inv_apply,
      inv_mul_cancel_right]
  | lower _ h ih => exact ih.lower (Nat.add_le_add_right h _)

theorem poly (hf : T.Build P n f) : T.Poly P n f := by
  intro l
  induction l generalizing f n with
  | nil => exact fun x => hf.value x
  | cons i l ih =>
    simpa only [iter,cost,List.map_cons,List.sum_cons,Nat.add_assoc] using ih (hf.shift i)

end Build

theorem Poly.mul (h : T.Poly P n f) (k : T.Poly P n g) : T.Poly P n (f*g) :=
  ((Build.base h).mul (.base k)).poly

theorem Poly.inv (h : T.Poly P n f) : T.Poly P n f⁻¹ :=
  (Build.base h).inv.poly

theorem Poly.comm (h : T.Poly P n f) (k : T.Poly P m g) : T.Poly P (n+m) ⁅f,g⁆ :=
  ((Build.base h).comm (.base k)).poly

#print axioms Poly.mul
#print axioms Poly.inv
#print axioms Poly.comm
end Cyclic.Orders.Nil.Malcev.Directions
end
