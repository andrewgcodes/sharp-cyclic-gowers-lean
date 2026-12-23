import OrdersCrossingRadix

/-! Replace every long integer axis by a common family
of short axes. Only the generators change. The same family
works for every point and both endpoints of a comparison. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
open Cyclic.Orders.Flag (X avg)
open NearFour (blockIndex)
open NearFour.Exact (InBox)
open Cyclic.Orders.Flag (box_neg box_sub box_mono)
variable {p r e L H T N : ℕ} {U : Fin e → ZMod p}
variable {x y a b z : ZMod p}
variable {n k : ℕ}


def expandBox (n : ℕ) : (k : ℕ) → (Fin e → ZMod p) → Fin (e*(k+1)) → ZMod p
  | 0, W => Fin.append (fun _ : Fin (e*0) => (0:ZMod p)) W
  | k+1, W => Fin.append (expandBox n k (fun i => (2:ℤ)^n • W i)) W

theorem expand_box (h : InBox U (n*k) x) :
    InBox (expandBox n k U) n x := by
  induction k generalizing U x with
  | zero =>
    rw [Nat.mul_zero] at h
    rw [expandBox]
    have hz : InBox (fun _ : Fin (e*0) => (0:ZMod p)) n 0 :=
      ⟨fun _ => 0,fun _ => by simp,by simp⟩
    simpa only [zero_add] using Flag.box_append hz (box_mono h (Nat.zero_le n))
  | succ k ih =>
    obtain ⟨c,hc,rfl⟩ := h
    choose u v hu hv he using fun i => split_digit (hc i)
    have h₁ : InBox (fun i => (2:ℤ)^n • U i) (n*k)
        (∑ i, u i • ((2:ℤ)^n • U i)) := ⟨u,hu,rfl⟩
    have h₂ : InBox U n (∑ i, v i • U i) := ⟨v,hv,rfl⟩
    have hm := Flag.box_append (ih h₁) h₂
    rw [expandBox]
    have hz : (∑ i, c i • U i) =
        (∑ i, u i • ((2:ℤ)^n • U i)) + ∑ i, v i • U i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [he i,add_smul,mul_smul]
    rw [hz]
    exact hm

lemma expand_along (h : Along U L x y a b) (hl : L ≤ n*k) :
    Along (expandBox n k U) n x y a b := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,expand_box (box_mono hc hl),he⟩

lemma expand_lines {v w : X p r} (h : LinesIn U L x y v w) (hl : L ≤ n*k) :
    LinesIn (expandBox n k U) n x y v w :=
  fun i => expand_along (h i) hl

#print axioms expand_box
#print axioms expand_along
#print axioms expand_lines

end Cyclic.Orders.Joint.Crossing
end
