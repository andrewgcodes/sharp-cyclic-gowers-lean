import OrdersReturnLayerCoarse

/-! One slope contributes a separately affine ordinary
term and a bilinear term between the single slot and the
opposite pair. The same coefficients feed the true output
and the residue coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts BiAffine)
open TripleSlope (entry companion)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p j k n m d r s l : ℕ} {E : Point (ZMod p) → Prop} {i : Fin 3}
open NearFour.Slope (Y read)
open NearFour.ShortGrid (Coeff)
open NearFour.Anchor (realZ)
open Refine (tags)
open Denom.Exact (ev)
variable {q a : ℕ}

section
structure SlopeRow (p d r q : ℕ) where
  lower : Opposite p r
  A : Vec d →ₗ[ℝ] Vec d
  P : MetricWord.BiForm (Fin d → Y q) lower.a lower.b
  W : Vec r →ₗ[ℝ] (Fin d → Y q)
  factor : ℕ

def SlopeRow.purePart (R : SlopeRow p d r q) (x : Vec d)
    (y : Vec R.lower.a) (z : Vec R.lower.b) : Y q :=
  R.factor • contractLin R.A x (R.P.eval y z)

def SlopeRow.crossPart (R : SlopeRow p d r q) : Vec d →ₗ[ℝ] Vec r →ₗ[ℝ] Y q :=
  R.factor • LinearMap.mk₂ ℝ (fun x w => contractLin R.A x (R.W w))
    (by intros;simp) (by intros;simp) (by intros;simp) (by intros;simp)

def SlopeRow.ordinary (R : SlopeRow p d r q) (X : ZMod p → Vec d)
    (i : Fin 3) (t : Point (ZMod p)) : Y q :=
  let z := companion i t
  R.purePart (X (entry i t)) (R.lower.X z.1) (R.lower.Y z.2)

def SlopeRow.coupled (R : SlopeRow p d r q) (X : ZMod p → Vec d)
    (i : Fin 3) (t : Point (ZMod p)) : Y q :=
  R.crossPart (X (entry i t)) (R.lower.H (companion i t))

lemma SlopeRow.parts (R : SlopeRow p d r q) (X : ZMod p → Vec d)
    (i : Fin 3) (t : Point (ZMod p)) :
    R.ordinary X i t + R.coupled X i t =
      R.factor • contractLin R.A (X (entry i t))
        (R.P.eval (R.lower.X (companion i t).1) (R.lower.Y (companion i t).2) +
          R.W (R.lower.H (companion i t))) := by
  rw [map_add,smul_add]
  rfl

#print axioms SlopeRow.parts
end

/-! A two-level presentation of a scalar function
on triples. Every factor depending on two positions has a
fixed order of its arguments. The dictionary depends only
on three integer tuples obtained by linear readings. -/
section
structure Sheet (p : ℕ) where
  d : ℕ
  X : ZMod p → Vec d
  coarse : ZMod p → Coeff d
  C : Vec d →ₗ[ℝ] Vec d
  oldWidth : Fin 3 → ℕ
  old : ∀ i, Opposite p (oldWidth i)
  q : ℕ
  oldMap : (∀ i, Fin (1+d+d) → Vec (oldWidth i)) →ₗ[ℝ] Vec q
  newWidth : Fin 3 → ℕ
  slope : ∀ i, SlopeRow p d (newWidth i) q
  a : ℕ
  V : Fin a → ℝ
  z : Point (Coeff d) → Fin a → ℤ
  D : ℕ
  B : Vec q

def Sheet.initial (S : Sheet p) (x : Point (ZMod p)) : Vec S.q :=
  S.oldMap (fun i j => collect 0 (S.C (S.X (entry i x))) j • (S.old i).H (companion i x))

def Sheet.word (S : Sheet p) := S.z ∘ tags S.coarse

def Sheet.response (S : Sheet p) (x : Point (ZMod p)) : Y S.q :=
  ∑ i, ((S.slope i).ordinary S.X i x + (S.slope i).coupled S.X i x)

def Sheet.Exact (S : Sheet p) (E : Point (ZMod p) → Prop)
    (F : Point (ZMod p) → ℝ) (n : ℕ) :=
  ∀ x, E x → ∃ v : Vec S.q, ‖v‖ ≤ 2^n ∧
    S.D • F x = (S.response x).1 + read S.B v + ev S.V (S.word x) ∧
    Coord.integral (v - (S.initial x - (S.response x).2))

structure Sheet.Bounded [NeZero p] (S : Sheet p) (E : Point (ZMod p) → Prop)
    (n r s k : ℕ) : Prop where
  lifted : Lifts n S.X
  clock : Align.Clock S.X
  coarse_linear : ∀ t, realZ (S.coarse t) = S.C (S.X t)
  coarse_size : ∀ t i, |S.coarse t i| ≤ ((2^n:ℕ):ℤ)
  pos : 1 ≤ S.D
  price : S.D ≤ 2^n
  oldOK : ∀ i, (S.old i).Valid n E i
  oldRank : ∀ i, S.oldWidth i ≤ r
  newOK : ∀ i, (S.slope i).lower.Valid n E i
  newRank : ∀ i, S.newWidth i ≤ r
  topRank : S.q ≤ s
  wordRank : S.a ≤ k
  side : ∀ y i, (S.z y i).natAbs ≤ 2^n
  alphabet : (Cube.values S.word).card ≤ 2^(n^2)

lemma Sheet.Bounded.size [NeZero p] {S : Sheet p} (h : S.Bounded E n r s k) :
    S.d ≤ n ∧ (∀ i, S.oldWidth i + S.newWidth i ≤ 2*r) :=
  ⟨h.lifted.size,fun i => (Nat.add_le_add (h.oldRank i) (h.newRank i)).trans (by omega)⟩

#print axioms Sheet.Bounded.size
end

end Cyclic.Orders.Joint.Response
end
