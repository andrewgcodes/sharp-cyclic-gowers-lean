import OrdersMixedGateQuad

/-! A simultaneous family of signed words applied to
a single mixed row preserves a joint palette on the suffix.
The palette index is chosen before the word or word coordinate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Guide
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Ordered (D Row)
open Stencil (boxes)
open Menu (eval)
variable {Y : ZMod p → Vec r} {W : Vec d} {U : Vec m}
open NearFour.PairProof
open NearFour.Three (Small)
variable {B : AxisFamily n Y} {s t : Slot p j}
open Cyclic.Orders.Joint.Mixed (Checks Leaf Family gate twin scale)
open Coefficients (chain tag)
open Ordered (Idx slice)
variable {f : ZMod p → ZMod p → ZMod p → ℝ}
    {j₀ e₀ s₀ α q : ℕ} {P Q R : Tags p j} {o h a : ZMod p}

section
open NearFour.Formal (eval_sub_fun eval_add_fun)

def side (n s t e : ℕ) := n+1+(s+(2*t+(t+e)))

def read (w : Fin r → Formal (ZMod p)) (q : ℕ) (g : ZMod p → ZMod p → ℝ) :
    Row 1 (ZMod p) (Vec r) :=
  fun y i => (w i).eval (fun x => q • g x (y 0))

theorem read_entry {g : ZMod p → ZMod p → ℝ} (F : Leaf j₀ e₀ W g)
    (hq : q ≤ 2^s₀) {w : Formal (ZMod p)} (hw : w.length ≤ 2^n)
    {y z : ZMod p} {t : Vec F.r} (ht : ∀ i, IBox (j₀+e₀) W ((F.C y + F.C z - F.C (y+z) - t) i)) :
    IBox (side n s₀ j₀ e₀) W
      (w.eval (fun x => q • g x y) + w.eval (fun x => q • g x z) -
        w.eval (fun x => q • g x (y+z)) - w.eval (fun x => q • eval t (F.z x))) := by
  let C := fun x => q • g x y + q • g x z - q • g x (y+z) - q • eval t (F.z x)
  have hc (x) : IBox (s₀+(2*j₀+(j₀+e₀))) W (C x) := by
    have he := Stencil.combine ht F.tuple.1 (F.tuple.2.1 x)
    have hh := Digits.rescale he hq le_rfl
    unfold C
    rw [F.formula,F.formula,F.formula]
    simpa only [eval,Pi.sub_apply,Pi.add_apply,smul_add,smul_sub,sum_add_distrib,
      sum_sub_distrib] using hh
  have hb : Menu.cost (Stack.net w) ≤ 2^(n+1) :=
    (Stack.net_mass w).trans ((Nat.mul_le_mul_right 2 hw).trans_eq (pow_succ _ _).symm)
  have hh := Wide.grouped hc hb
  rw [Stack.net_eval] at hh
  rw [← eval_add_fun,← eval_sub_fun,← eval_sub_fun]
  exact hh

theorem read_chain {g : ZMod p → ZMod p → ℝ} (F : Leaf j₀ e₀ W g)
    (ht : 1 ≤ j₀) (hq : q ≤ 2^s₀) (w : Fin r → Formal (ZMod p)) (hw : ∀ i, (w i).length ≤ 2^n) :
    chain (boxes r (side n s₀ j₀ e₀) W) 1 j₀ (read w q g) := by
  obtain ⟨P,hP⟩ := F.row
  refine ⟨fun _ => trivial,fun k _ i => (w i).eval (fun x => q • eval (P k) (F.z x)),
    fun _ => trivial,?_⟩
  intro y z
  obtain ⟨k,hk⟩ := hP y z
  refine ⟨k,?_⟩
  change ∀ i, (NearFour.Exact.Spectral.boxBalls (side n s₀ j₀ e₀) W).near j₀ _
  intro i
  obtain ⟨u,hu,he⟩ := read_entry F hq (hw i) (y:=y) (z:=z) (t:=P k)
    (fun j => Walks.from_radius (hk j) Nat.lt_two_pow_self.le)
  exact ⟨u,fun j => (hu j).trans (Nat.le_mul_of_pos_left _ (by omega)),he⟩

#print axioms read_entry
#print axioms read_chain
end

/-! The same pair of words per axis is used for all
suffix inputs. Joint regularity of the whole output tuple only
charges three copies of the original defect labels. -/
section
lemma pair_bounds (P : ZMod p → Idx j) (Q : ZMod p → Idx j × Idx j)
    (i : Fin B.m) :
    (pair B P Q i).1.length ≤ 2^n ∧ (pair B P Q i).2.length ≤ 2^n := by
  unfold pair
  split
  next h =>
    exact ⟨h.choose_spec.choose_spec.2.2.1,h.choose_spec.choose_spec.2.2.2.1⟩
  next => simp

def asRow (φ : ZMod p → Vec r) : Row 1 (ZMod p) (Vec r) := fun x => φ (x 0)

theorem axis_chain (F : Family j₀ e₀ W f) (ht : 1 ≤ j₀) (hq : q ≤ 2^s₀)
    (B : AxisFamily n Y) (P Q R : Tags p j) (o h a : ZMod p) :
    chain (boxes B.m (side n s₀ j₀ e₀) W) 1 (j₀+(j₀+j₀))
      (asRow (axis B (Cyclic.Orders.Joint.Mixed.scale q f) P Q R o h a)) := by
  let v := o-a-h
  let w := pair B (P a) (fun x => (Q h x,R v x))
  have hw := pair_bounds (B:=B) (P a) (fun x => (Q h x,R v x))
  let A := fun i => (w i).1
  let C := fun i => (w i).2
  have hA := read_chain (F.row a) ht hq A (fun i => (hw i).1)
  have hC (b) := read_chain (F.row b) ht hq C (fun i => (hw i).2)
  have cb := Coefficients.chain_bounds (H:=ZMod p) (boxes B.m (side n s₀ j₀ e₀) W) 1
  convert cb.sub hA (cb.add (hC h) (hC v)) using 1
  funext y i
  simp only [asRow,axis,chosen,mark,leg,read,Pi.sub_apply,Pi.add_apply,
    Pi.zero_apply,sub_zero,Formal.eval_add_fun,A,C,w,v]
  rfl

#print axioms axis_chain
end

end Cyclic.Orders.Joint.Guide
end
