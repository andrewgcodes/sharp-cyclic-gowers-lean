import OrdersArrayLiftScaledVisit

/-! Reuse the original normalized signal at every requested point.
All three shifts may use the full common list of digits. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Rebase (Low visit)
open NearFour.Sweep (Seed site)
open ArrayLift (Placement JointReadout placedCost placedRate selected)
variable {P p K A B T m n : ℕ}
variable {W : Low p → ZMod P → ℂ} {ι : Type} {v : ι → ZMod P} {u : ι → Low p}


theorem Mode.placed [NeZero P] [NeZero p] (h : Mode P p K n W) (D : Placement m (B*n) v u)
    (hn : 1 ≤ n) (hb : 1 ≤ B) (ha : K ≤ A) (hm : m ≤ A*n) :
    Nonempty (JointReadout 3 (placedCost 3 A B) (placedRate 3 A B) n
      (fun i z t => W (z+u i) (t+v i))) := by
  obtain ⟨d,_,G,hg,_,hl,hs,_,_,hp,_,a,b,c,ht,F,L,hL,_,hf,hc,_,he⟩ := h
  have hu : L ≤ 1 := (le_add_of_nonneg_left (norm_nonneg (F 0))).trans (hf 0)
  have hF : G.Decoder 1 1 F := by
    refine ⟨fun x => (le_add_of_nonneg_right hL).trans (hf x),?_⟩
    intro x y
    exact (hc x y).trans (mul_le_mul_of_nonneg_right hu (G.dist_nonneg _ _))
  exact ArrayLift.scaled_visit D hl hs hg (hp.enlarge ha le_rfl)
    (by decide) hn hb hm ht hF he

lemma trial_bound (hT : T ≤ 2^(B*n)) (j : Fin T) :
    |((j.val : ℤ) : ℝ)| ≤ (2:ℝ)^(B*n) := by
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast j.isLt.le.trans hT

lemma selected_zero (i : Option (Fin m)) :
    selected (fun _ => (0 : Low p)) i = 0 := by
  cases i <;> rfl

#print axioms Mode.placed
#print axioms trial_bound
#print axioms selected_zero

end Cyclic.Orders.Joint.Radix
end
