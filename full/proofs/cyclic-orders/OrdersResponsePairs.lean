import OrdersResponseForm

/-! Pair charts for an arbitrary joint target. The scalar compression
is additive, so separate the integral discrepancies before applying
the inverse and restore the same real lifts afterwards. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open NearFour (Vec BiAffine Lifts)
open NearFour.Exact
variable {V : Type} [AddCommGroup V] [Module ℝ V] {p r s d n : ℕ}

def compensate (P : Form r s V) (Q : Fin d → Form r s V) : Form r s V where
  const := P.const - ∑ i, (Q i).const
  left := P.left - ∑ i, (Q i).left
  right := P.right - ∑ i, (Q i).right
  bil := P.bil - ∑ i, (Q i).bil

lemma compensate_eval (P : Form r s V) (Q : Fin d → Form r s V) (x : Vec r) (y : Vec s) :
    (compensate P Q).eval x y = P.eval x y - ∑ i, (Q i).eval x y := by
  simp only [Form.eval,compensate,LinearMap.sub_apply,LinearMap.sum_apply,sum_add_distrib]
  abel

def times (v : V) : ℝ →+ V where
  toFun c := c • v
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

def restored (b : ℝ →+ V) (U : Vec d) (P : BiAffine r s) (Q : Fin d → BiAffine r s) :=
  compensate (push b (Rechart.addScaled P (Pivot.combine U Q) 1))
    (fun i => push (times (b (U i))) (Q i))

lemma restored_eval [NeZero p] (b : ℝ →+ V) (U : Vec d) (P : BiAffine r s)
    (Q : Fin d → BiAffine r s) {x : Vec r} {y : Vec s}
    (hx : GridPoint p x) (hy : GridPoint p y) {e : Vec d}
    (he : ∀ i, ∃ z : ℤ, e i - (Q i).eval x y = z) :
    b (P.eval x y + ∑ i, U i * e i) =
      (restored b U P Q).eval x y + ∑ i, e i • b (U i) := by
  unfold restored
  rw [compensate_eval,push_eq b _ hx hy,Rechart.eval_addScaled,Pivot.eval_combine,one_mul]
  simp_rw [push_eq _ _ hx hy]
  rw [map_add,map_add,map_sum,map_sum,add_sub_assoc,add_assoc,← sum_sub_distrib,← sum_add_distrib]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨z,hz⟩ := he i
  change _ = b _ - (Q i).eval x y • b (U i) + e i • b (U i)
  rw [sub_add_eq_add_sub,add_sub_assoc,← sub_smul,hz,Int.cast_smul_eq_zsmul,
      ← map_zsmul,← map_add,zsmul_eq_mul,mul_comm (z:ℝ),← mul_add]
  rw [← hz]
  ring_nf

def Represents (n : ℕ) (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → V)
    (Z : ZMod p → Vec r) (Y : ZMod p → Vec s) (U : Fin d → V) (P : Form r s V)
    (Q : Fin d → BiAffine r s) : Prop :=
  ∀ a x, D (a,x) → ∃ e : Vec d, (∀ i, |e i| ≤ (2:ℝ)^n) ∧
    (∀ i, ∃ z : ℤ, e i - (Q i).eval (Z a) (Y x) = z) ∧
    q a x = P.eval (Z a) (Y x) + ∑ i, e i • U i

theorem pair_chart (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ M : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V]
      (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → V),
      eps (A*t^b) ≤ Cube.pr D → Separate D q →
      ∃ S, (∀ z, S z → D z) ∧ eps (C*t^b) ≤ Cube.pr S ∧
        ∃ (r s d : ℕ) (Z : ZMod p → Vec r) (Y : ZMod p → Vec s)
          (U : Fin d → V) (P : Form r s V) (Q : Fin d → BiAffine r s),
          Lifts (C*t^b) Z ∧ Lifts (C*t^b) Y ∧ d ≤ C*t^(b+1) ∧
          Represents (C*t^b) S q Z Y U P Q := by
  obtain ⟨C,hC,H⟩ := NearFour.pairs b hb A ha
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨M,hM⟩ := H t ht
  refine ⟨M,?_⟩
  intro p _ hp V _ _ D q hd hq
  obtain ⟨a,v,hv⟩ := scalarize (Function.uncurry q)
  have h : Separate D (fun i j => a (q i j)) := by
    constructor
    · intro i w x y z hw hx hy hz he
      rw [←map_add,←map_add,hq.1 i w x y z hw hx hy hz he]
    intro j w x y z hw hx hy hz he
    rw [←map_add,←map_add,hq.2 j w x y z hw hx hy hz he]
  obtain ⟨S,hS,hp',r,s,d,Z,Y,U,P,Q,hZ,hY,hl,he⟩ := hM hp _ _ hd h
  refine ⟨S,hS,hp',r,s,d,Z,Y,v ∘ U,restored v U P Q,Q,hZ,hY,hl,?_⟩
  intro i j hij
  obtain ⟨e,hb',hc,he'⟩ := he i j hij
  refine ⟨e,hb',hc,?_⟩
  exact (hv (i,j)).symm.trans ((congrArg v he').trans
    (restored_eval v U P Q (on_grid hZ i) (on_grid hY j) hc))

#print axioms restored_eval
#print axioms pair_chart
end Cyclic.Orders.Joint.Response
end
