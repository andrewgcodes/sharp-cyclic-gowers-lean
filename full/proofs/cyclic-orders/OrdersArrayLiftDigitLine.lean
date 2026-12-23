import OrdersArrayLiftPlacedVisit

/-! Use the same integer digits in the three cyclic coordinates.
Each coefficient can be lifted separately, without a bound on its size
or on the number of times the resulting sum crosses the period. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}
variable {x : Vec d}
variable {I : Sample m → Vec d} {z : Sample m} {K : ℝ}
open Rebase (Low ClockTriple word visit)
variable {e N p L : ℕ} {H : Model e} {φ : Vec d → Vec e} {a b c : Vec d}
  {R : Sample m → Vec e → Vec d} {F : Vec d → ℂ}
variable {f : Sample m → ℝ}
variable {a' b' c' : Vec d}
variable {ι : Type} {v : ι → ZMod N} {u : ι → Low p}
variable {B : Type} [AddCommGroup B]


def digitLine (s : B) (w : Fin m → B) (t : Fin m → ℤ) : B :=
  s + ∑ j, t j • w j

def liftLine [NeZero N] (s : ZMod N) (w : Fin m → ZMod N) : Sample m → ℝ :=
  sampleLine s.val (fun j => (w j).val)

lemma liftLine_exact [NeZero N] (s : ZMod N) (w : Fin m → ZMod N) (t : Fin m → ℤ) :
    ∃ l : ℤ, liftLine s w (fun j => (t j : ℝ)) = l ∧ (l : ZMod N) = digitLine s w t := by
  refine ⟨(s.val : ℤ) + ∑ j, ((w j).val : ℤ) * t j,?_,?_⟩
  · simp only [liftLine,sampleLine,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  simp only [digitLine,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val,zsmul_eq_mul,mul_comm]

lemma digitLine_apply (s : Low p) (w : Fin m → Low p) (t : Fin m → ℤ) (i : Fin 2) :
    digitLine s w t i = digitLine (s i) (fun j => w j i) t := by
  simp only [digitLine,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]

def Placement.affine [NeZero N] [NeZero p] (t : ι → Fin m → ℤ)
    (ht : ∀ i j, |(t i j : ℝ)| ≤ (2:ℝ)^n)
    (s : ZMod N) (w : Fin m → ZMod N) (x : Low p) (y : Fin m → Low p)
    (hv : ∀ i, digitLine s w (t i) = v i) (hu : ∀ i, digitLine x y (t i) = u i) :
    Placement m n v u where
  digits i j := (t i j : ℝ)
  integral i j := ⟨t i j,rfl⟩
  box := ht
  high := liftLine s w
  low₀ := liftLine (x 0) (fun j => y j 0)
  low₁ := liftLine (x 1) (fun j => y j 1)
  degree := ⟨depth_line _ _,depth_line _ _,depth_line _ _⟩
  lifts i := by
    obtain ⟨l,hl,el⟩ := liftLine_exact s w (t i)
    obtain ⟨a,ha,ea⟩ := liftLine_exact (x 0) (fun j => y j 0) (t i)
    obtain ⟨b,hb,eb⟩ := liftLine_exact (x 1) (fun j => y j 1) (t i)
    refine ⟨l,a,b,hl,ha,hb,el.trans (hv i),?_⟩
    rw [← hu i]
    funext j
    rw [digitLine_apply]
    fin_cases j
    · exact ea
    exact eb

#print axioms liftLine_exact
#print axioms digitLine_apply
#print axioms Placement.affine

end Cyclic.Orders.Joint.ArrayLift
end
