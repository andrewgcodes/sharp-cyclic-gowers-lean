import OrdersStart
import OrdersTrim
import OrdersControl
import OrdersGowersCompletion
import OrdersDescentCode
import OrdersDescentChord
import OrdersNetwork

/-!
# Rational rank on sparse affine cubes

All derivative lists are constructed before the entropy minimization.
Only their length for a single displacement enters the dimension bound.
There is no restriction on the exponent of the finite group.
-/
noncomputable section
namespace Cyclic.Orders
open Finset Sharp
open scoped Classical
set_option autoImplicit false

lemma poly_mono {a b n : ℕ} (hn : 1 ≤ n) (h : a ≤ b) : a*n^a ≤ b*n^b :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right hn h)

theorem sparse_succ {k : ℕ} (ih : Sparse k) : Sparse (k+1) := by
  obtain ⟨d,m,hd,⟨c⟩⟩ := code (k+1) (by omega)
  obtain ⟨a,ha,hA⟩ := completion (k+1) d (by omega) (by omega)
  obtain ⟨b,hb,hB⟩ := derivative_lists ih
    (show Reflection k from fun A R q h => base_to_all A R q h)
  obtain ⟨α,e,hα,hα',he,hE⟩ := optimize d m (by omega) c.bits c.sep
  let l := a+m*m+1
  have hl : 1 ≤ l := by unfold l;omega
  let r := b + e
  obtain ⟨g,hg,hG⟩ := geometric m c.many c.coeff c.nz α hα hα' r (by unfold r;omega)
  let C := g*l^g+2*r*l
  have hC : g ≤ C := (Nat.le_mul_of_pos_right g (pow_pos hl _)).trans
    (Nat.le_add_right _ _)
  refine ⟨C,hg.trans hC,?_⟩
  intro n hn H V _ _ _ _ A q h
  have hn' : 2 ≤ l*n := hn.trans (Nat.le_mul_of_pos_left n hl)
  obtain ⟨B,hlist,hmiss⟩ := hB hn' A q
  let X := fun i => (slot (H := H) (c.bits i))
  let E := fun x : Params d H => full (k+1) A q x ∧ safe X B x
  have hdens : eps (l*n) ≤ Cube.pr E := by
    refine (eps_le (Nat.mul_le_mul_right n (show a+1 ≤ l by unfold l;omega))).trans ?_
    exact trim hn (hA hn A q h) (fun i j hij => chord_loss hd _ _ (c.sep i j hij) A q B hmiss)
  obtain ⟨ν,hs,hkl,hc⟩ := hE hn' E hdens
  have hk : ν.KL (Law.unif _) ≤ (r:ℝ)*(l*n:ℕ) :=
    hkl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold r;omega)) (by positivity))
  have hu (i j) (hij : i ≠ j) :
      (Law.unif (Params d H)).map (fun x => (X i x,X j x-X i x)) = Law.unif (H × H) :=
    chord_uniform _ _ (c.sep i j hij)
  have hh (x) (hx : 0 < ν.mass x) : ∑ i, c.coeff i • q (X i x) = 0 :=
    c.rel (fun w => q (slot w x)) (hs x hx).1.2
  have hbr : b ≤ r := Nat.le_add_right _ _
  have hl' := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right (l*n) hbr)
  obtain ⟨i,W,hfin,hw,hon⟩ := hG hn' ν X q B hk hu hc hh hl'
    (poly_mono (by omega) hbr) hlist (fun x hx => (hs x hx).2)
  have hsupport := slot_support (slot_uniform (c.bits i)) hk
  refine ⟨fun y => 0 < (ν.map (X i)).mass y,?_,(eps_le ?_).trans hsupport,
    W,hfin,hw.trans ?_,hon⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (ν.map_support _ _).mp hy
    exact (hs x hx).1.1 (c.bits i)
  · rw [← mul_assoc (2*r) l n]
    exact Nat.mul_le_mul_right n (Nat.le_add_left _ _)
  · rw [mul_pow,← mul_assoc]
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by omega) hC)

theorem sparse (k : ℕ) : Sparse k := by
  induction k with
  | zero => exact sparse_zero
  | succ k ih => exact sparse_succ ih

#print axioms sparse_succ
#print axioms sparse
end Cyclic.Orders
end
