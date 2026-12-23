import OrdersFractionArc

/-! Retain simultaneous real and integer
Freiman laws with an explicit two-bit cost per position.
The shift for each coordinate is fixed for all inputs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}


def floors (f : ZMod p → ZMod p → Vec d) (x y : ZMod p) (i : Fin d) :=
  ⌊f x y i⌋

def angles (f : ZMod p → ZMod p → Vec d) (c : Vec d) (x y : ZMod p) (i : Fin d) :=
  Int.fract (f x y i) - c i

lemma parts (f : ZMod p → ZMod p → Vec d) (c : Vec d) (x y : ZMod p) :
    f x y = c + angles f c x y + cast d (floors f x y) := by
  funext i
  change _ = c i + (Int.fract (f x y i) - c i) + (⌊f x y i⌋:ℝ)
  unfold Int.fract
  ring

lemma floor_law {T : ZMod p → Prop} {g : ZMod p → Vec d}
    (h : Freiman T g) (c : Fin d → Fin 4) (hc : ∀ x, T x → ∀ i, arc (g x i) = c i) :
    Freiman T (fun x i => ⌊g x i⌋) := by
  intro x y z w hx hy hz hw he
  funext i
  exact square_floor (congrFun (h x y z w hx hy hz hw he) i)
    (hc _ hx i) (hc _ hy i) (hc _ hz i) (hc _ hw i)

lemma angle_law {T : ZMod p → Prop} {g : ZMod p → Vec d} {c : Vec d}
    (h : Freiman T g) (hf : Freiman T (fun x i => ⌊g x i⌋)) :
    Freiman T (fun x i => Int.fract (g x i) - c i) := by
  intro x y z w hx hy hz hw he
  funext i
  have h₁ := congrFun (h x y z w hx hy hz hw he) i
  have h₂ := congrArg (Int.cast : ℤ → ℝ) (congrFun (hf x y z w hx hy hz hw he) i)
  simp only [Pi.add_apply,Int.cast_add] at h₁ h₂
  simp only [Pi.add_apply,Int.fract]
  linarith only [h₁,h₂]

theorem narrow [NeZero p] (hp : eps n ≤ pr D) (hf : Separate D f) :
    ∃ T : ZMod p × ZMod p → Prop, (∀ z, T z → D z) ∧ eps (n+2*d) ≤ pr T ∧
      ∃ c : Vec d, (∀ x y, T (x,y) → ∀ i, |angles f c x y i| ≤ 1/8) ∧
        Separate T (floors f) ∧ Separate T (angles f c) := by
  have he : Fintype.card (Fin d → Fin 4) = 2^(2*d) := by rw [pow_mul];simp
  let e := Fintype.equivFinOfCardEq he
  let g (z : ZMod p × ZMod p) := fun i => arc (f z.1 z.2 i)
  obtain ⟨j,hj⟩ := Ordered.freeze_tag (j:=2*d) (fun z => e (g z)) hp
  let T := fun z => e (g z) = j ∧ D z
  have ht : ∀ z, T z → D z := fun _ h => h.2
  have hc (x y : ZMod p) (h : T (x,y)) (i) : arc (f x y i) = e.symm j i := by
    rw [← h.1,Equiv.symm_apply_apply]
  have hs : Separate T f := by
    constructor
    · intro x a b c d ha hb hc hd
      exact hf.1 x _ _ _ _ (ht _ ha) (ht _ hb) (ht _ hc) (ht _ hd)
    · intro y a b c d ha hb hc hd
      exact hf.2 y _ _ _ _ (ht _ ha) (ht _ hb) (ht _ hc) (ht _ hd)
  have hw : Separate T (floors f) :=
    ⟨fun x => floor_law (hs.1 x) (e.symm j) (hc x),
      fun y => floor_law (hs.2 y) (e.symm j) (fun x => hc x y)⟩
  let c := mid ∘ e.symm j
  exact ⟨T,ht,hj,c,fun x y h i => centered_arc (hc x y h i),hw,
    fun x => angle_law (c:=c) (hs.1 x) (hw.1 x),
    fun y => angle_law (c:=c) (hs.2 y) (hw.2 y)⟩

#print axioms parts
#print axioms narrow

end Cyclic.Orders.Joint.Fraction
end
