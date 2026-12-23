import OrdersRadixPackedNear

/-! For a specified collection of offsets, use one model
before the period and additive direction are chosen. The same
generator then serves all offsets and all row comparisons. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}
open ArrayLift (Depth Filtered fullGrading)
variable {N m : ℕ} {F : PairFamily p U C n axis} {v : ZMod N →+ Point (ZMod p)}
  {i : Fin r} {l : Fin (U*n)}
open ArrayLift (layerCost chainRate periodic_array Transport Observes)
variable {A : ℕ} {t : Sample m → Vec 3}
variable {u : Sample m} {s : Point (ZMod p)} {x y : ZMod N} {K L : ℕ}
variable {ι : Type} {J D₀ : ℕ} {bits : ι → ℕ}


def OrbitTest (C L : ℕ) (H : Fin r → Table p n) (axis : Fin r → Fin 3)
    (S : Point (ZMod p) → Prop) (label : Point (ZMod p) → Fin (2^(K*n)))
    (offset : ι → Point (ZMod p)) : Prop :=
  ∃ d ≤ C*n^3, ∃ G : Model d, G.step = 3 ∧ G.Realized ∧ G.Rationality 1 ∧
    G.PresentationHeight 1 ∧ IntegerLaw G ∧ SignedAxes G ∧ profile G.w 4 C n ∧
    Fintype.card (Layer G.w 4) = 0 ∧
    ∀ (N : ℕ) [NeZero N] (v : ZMod N →+ Point (ZMod p)),
      ∃ g, G.Linear N g ∧ (∀ q : ℕ, 0 < q → q < N → ¬Nil.integral (G.pow g q)) ∧
        ∀ x y : ZMod N, G.dist (G.orbit g x) (G.orbit g y) ≤ eps (L*n) →
          ∀ i, let s := offset i; S (s+v x) → S (s+v y) → label (s+v x) = label (s+v y) →
               RowsClose H axis (s+v x) (s+v y)

theorem FamilyRows.orbit_test (Q : FamilyRows U C L K H axis S) (hn : 1 ≤ n)
    (R : PeriodicFamily Q.family A t) (offset : ι → Point (ZMod p))
    (h : ∀ (N : ℕ) [NeZero N] (v : ZMod N →+ Point (ZMod p)) (x y : ZMod N),
      PeriodicNear R v L x y → ∀ i, let s := offset i; S (s+v x) → S (s+v y) → Q.label (s+v x) = Q.label (s+v y) →
          RowsClose H axis (s+v x) (s+v y)) :
    OrbitTest (packedCost r U C A) (chainRate 3 (C+A)+L) H axis S Q.label offset := by
  refine ⟨_,packed_size R hn,packedModel R,packed_step R,packed_realized R,
    (packed_heights R).1,(packed_heights R).2,packed_integer R,packed_signed R,
    packed_profile R hn,packed_fourth R,?_⟩
  intro N _ v
  refine ⟨_,packed_linear R v,packed_exact R v,?_⟩
  intro x y hd
  exact h N v x y (packed_near (R:=R) (v:=v) (x:=x) (y:=y) hd)

#print axioms FamilyRows.orbit_test

end Cyclic.Orders.Joint.Radix
end
