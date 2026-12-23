import OrdersArrayLiftReduce

/-! Apply the integral corrections on the right in order
of increasing weight. The mixed terms with a correction
of weight k vanish through weight k. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {P : MvPolynomial (Fin m) ℝ}
variable (G : Model d) {X : Sample m → Vec d}


def Reduced (k : ℕ) (B : Sample m → Vec d) : Prop :=
  ∀ a, G.w a < k → Small (G.w a) (fun z => B z a)

lemma reduce_next {B Y : Sample m → Vec d}
    (hb : Reduced G k B) (hy : ∀ z, G.level k (Y z))
    (hs : ∀ a, G.w a = k → Small (G.w a) (fun z => B z a + Y z a)) :
    Reduced G (k+1) (fun z => G.mul (B z) (Y z)) := by
  intro a ha
  have he : (fun z => G.mul (B z) (Y z) a) = (fun z => B z a + Y z a) :=
    funext fun z => G.mul_low (G.level_one _) (hy z) a (by omega)
  rw [he]
  by_cases h : G.w a = k
  · exact hs a h
  have hl : G.w a < k := by omega
  have hz (z) := hy z a hl
  simpa only [hz,add_zero] using hb a hl

theorem reduce_through (hx : Filtered G.w 0 X) (k : ℕ) :
    ∃ B I : Sample m → Vec d, Filtered G.w 0 B ∧ Filtered G.w 0 I ∧
      (∀ z, Nil.integral z → Nil.integral (I z)) ∧
      (∀ z, B z = G.mul (X z) (I z)) ∧ Reduced G k B := by
  induction k with
  | zero =>
    exact ⟨X,fun _ => 0,hx,fun _ => Depth.zero _ _,fun _ _ => Nil.integral_zero,
      fun z => (G.mul_zero (X z)).symm,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨B,I,hb,hi,hz,he,hr⟩ := ih
    obtain ⟨Y,hy,hyz,hl,hs⟩ := adjust_layer G hb k
    refine ⟨_,_,filtered_mul G hb hy,filtered_mul G hi hy,
      fun z h => G.mul_integral (hz z h) (hyz z h),?_,reduce_next G hr hl hs⟩
    intro z
    rw [he,G.assoc]

#print axioms reduce_next
#print axioms reduce_through

end Cyclic.Orders.Joint.ArrayLift
end
