import OrdersRadixPairProjection

/-! A pair observation has its original weighted degree for
any grading in which the three input coordinates are affine.
This includes joint arrays of a live parameter and sample variables. -/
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
variable {U L : ℕ} {z : Seed P} {x b b' : Low p} {w : ι → ZMod P} {ε : ℝ}
open Sharp (eps)
open Response (Point)
variable {a r j : ℕ} {width : Fin r → ℕ} {axis : Fin r → Fin 3}
  {q : (i : Fin r) → Low p → Fin (width i) → ℝ} {E : Point (ZMod p) → Prop}
  {M : Measurements p P width}
open Cube (pr)
variable {H : Fin r → Table p n} {D : Point (ZMod p) → Prop}
open ArrayLift (Sample Depth Filtered realWord filtered_word reduce_clocks)
open Rebase (digit digit_cast digit_real)
variable {k : ℕ} {S : ι → Low p → ZMod P → ℂ}
open NearFour.Exact (center center_bound)
variable {X : Type} {d : ℕ}


lemma power_grade (D : Nil.Grading X) (G : Model d) (a : Vec d)
    {f : X → ℝ} (hf : D.deg 1 f) (i : Fin d) :
    D.deg (G.w i) (fun y => G.powerReal a (f y) i) := by
  simp only [← G.exp_log_line]
  apply Nil.PolynomialOps.model_exp D (G:=G) (p:=fun y => f y • G.log a)
  intro l
  simp only [Pi.smul_apply,smul_eq_mul]
  simpa only [mul_comm (G.log a l)] using D.mono (G.positive l) (D.scale (G.log a l) hf)

variable [NeZero P] [NeZero p]

def pairChart (J : JointReadout k A L n S) (i : Fin 3) (t : Vec 3) :=
  lowChart J (realPair i t)

theorem pair_grade (D : Nil.Grading X) (J : JointReadout k A L n S) (i : Fin 3)
    {t : X → Vec 3} (ht : ∀ l, D.deg 1 (fun y => t y l)) (q : Fin J.dim) :
    D.deg (J.model.w q) (fun y => pairChart J i (t y) q) := by
  simp only [pairChart,lowChart,realWord,ArrayLift.power_zero,Model.zero_mul,realPair]
  exact Nil.PolynomialOps.prod D (G:=J.model)
    (p:=fun y => J.model.powerReal J.second ((p:ℝ)*t y (pairSlot i 0)))
    (q:=fun y => J.model.powerReal J.third ((p:ℝ)*t y (pairSlot i 1)))
    (power_grade D J.model J.second (D.scale p (ht (pairSlot i 0))))
    (power_grade D J.model J.third (D.scale p (ht (pairSlot i 1)))) q

theorem pair_joint (J : JointReadout k A L n S) (i : Fin 3)
    {t : ℤ × Sample m → Vec 3} (ht : ArrayLift.JointFamily (fun _ => 1) t) :
    ArrayLift.JointFamily J.model.w (fun y => pairChart J i (t y)) :=
  pair_grade (ArrayLift.jointGrading m) J i (t:=t) ht

theorem pair_distance (J : JointReadout k A L n S) (i : Fin 3) (s t : Point (ZMod p)) :
    gapAt J (pairAt i s) (pairAt i t) =
      J.model.dist (pairChart J i (tripleCenter s)) (pairChart J i (tripleCenter t)) := by
  rw [low_distance,pairChart,pairChart,real_pair,real_pair]

theorem pair_kernel (J : JointReadout k A L n S) (i : Fin 3) (s t : Point (ZMod p)) :
    J.model.EquivMod (pairChart J i (tripleCenter s)) (pairChart J i (tripleCenter t)) ↔
      pairProjection p i s = pairProjection p i t := by
  rw [pairChart,pairChart,real_pair,real_pair,low_chart_coset]
  rfl

#print axioms power_grade
#print axioms pair_grade
#print axioms pair_joint
#print axioms pair_distance
#print axioms pair_kernel

end Cyclic.Orders.Joint.Radix
end
