import OrdersPromoteExactFourFibre
import OrdersPromoteExactFourSettle

/-! A stage controls every possible tuple of the other leaves
simultaneously, before sampling the signed sum. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset Balls
open scoped Classical Pointwise
set_option autoImplicit false

def updates (r : ℕ) := 512 * 2^(r/16)
def testBits (r J : ℕ) := 2^(depth r) * (J+1)
def fee (r d J : ℕ) := 2^(depth r) * (d*(J+1))

structure Step (r R a b J q d e : ℕ) : Prop where
  pos : 1 ≤ J
  scale : 1 ≤ b
  gap : 2^(updates r)*b ≤ a
  alphabet : J+1+1 ≤ a
  block : (2^q-1)*(J+1) ≤ a
  length : R < q*d
  width : 4*(2*2^(depth r)*b + 2^(depth r)*(d*(2*q+1)*b)) ≤ 2^e

variable {G L I : Type} [AddCommGroup G] [AddCommGroup L]
  {r R a b J q d e : ℕ} {P : Finset I} {V Z : Set G} {S : Finset L}
  {M : L →+ (I → G)} {μ : Law ↥S}

def Invariant (M : L →+ (I → G)) (P : Finset I) (V : Set G) (μ : Law ↥S) (a J : ℕ) :=
  ∀ i, 0 < μ.mass i → cost (sums a (fam M S P i)) V ≤ J

lemma Invariant.cover (h : Invariant M P V μ a J) (hv : SymmZero V) (hs : V ⊆ Z)
    (i : S) (hi : 0 < μ.mass i) :
    HalvingCover (sums a (fam M S P i)) Z (J+1) :=
  (cover_of_cost (sums_finite (deltas_finite _ _) _) hv.1 (h i hi)).mono Set.Subset.rfl hs le_rfl

lemma allowance (r J : ℕ) : (updates r:ℝ) * ((J:ℝ)/2 * failure r) = J := by
  unfold updates failure
  push_cast
  field_simp
  ring

lemma Step.prepare (h : Step r R a b J q d e) (hv : SymmZero V) (hp : P.Nonempty)
    (hi : Invariant M P V μ a J) :
    ∃ Z, SymmZero Z ∧ V ⊆ Z ∧ Trace R (updates r*e) (updates r*fee r d J) Z V ∧
      Settled μ (fam M S P) b R e (fee r d J) ((J:ℝ)/2 * failure r) Z := by
  apply settle (n := updates r) (fun _ => deltas_symm _ hp)
    (fun _ => deltas_finite _ _) hv (by unfold failure; positivity)
  rw [allowance]
  apply μ.avg_of_le
  intro i hw
  exact Nat.cast_le.mpr ((cost_mono (sums_finite (deltas_finite _ _) _) hv.1
    (sums_order (deltas_symm _ hp).1 h.gap) Set.Subset.rfl).trans (hi i hw))

def good (M : L →+ (I → G)) (P : Finset I) (Z : Set G) (b J r : ℕ)
    (w : Tree (↥S) (depth r)) : Prop :=
  cost (sums b (fam M S P (first _ w)) ∩ others M P Z b _ w) (sums 2 Z) ≤ J/2

lemma Step.success (h : Step r R a b J q d e) (hv : SymmZero V) (hp : P.Nonempty)
    (hi : Invariant M P V μ a J) (hz : SymmZero Z) (hsub : V ⊆ Z)
    (ht : Settled μ (fam M S P) b R e (fee r d J) ((J:ℝ)/2 * failure r) Z) :
    (powerLaw μ (depth r)).probability (fun w => ¬good M P Z b J r w) ≤ failure r := by
  apply first_fibre
  intro w hw
  let T := (univ.erase (0 : Fin (2^depth r)))
  let A := fun i => fam M S P (leaf (depth r) w i)
  have ha (i) (_ : i ∈ T) : SymmZero (A i) := deltas_symm _ hp
  have hc (i) (_ : i ∈ T) : HalvingCover (sums a (A i)) Z (J+1) :=
    hi.cover hv hsub _ (leaf_supported hw i)
  have hcard : T.card ≤ 2^depth r := by simpa using card_le_univ T
  have htr := pool_cost hz T A ha hcard hc h.alphabet h.block h.length h.width Nat.one_le_two_pow
  simp only [good,first_resample,others_fixed]
  exact settled_probability h.pos ht (pool_symm hz T A ha)
    (pool_contains hz Nat.one_le_two_pow h.scale T A ha) htr

#print axioms Step.prepare
#print axioms Step.success
end Cyclic.Orders.NearFour.Exact.Halve
end
