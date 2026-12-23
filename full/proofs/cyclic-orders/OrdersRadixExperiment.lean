import OrdersRadixCompareReadings

/-! Fix the high prime, calibrated shifts and one dense
domain of triples. The sampling seed can be chosen later
for any prescribed probability law on that domain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}
open Return.Product (Freiman)
open Response (Point supportedPairs onPairs)
open Response.TripleSlope (companion)
open Response.Refine (shadow)
variable {D E : Point (ZMod p) → Prop} {i : Fin 3} {a v : ℕ}
variable {r : ℕ} {axis : Fin r → Fin 3} {β : Fin r → Low p → ZMod P}
variable {width : Fin r → ℕ} {q : (i : Fin r) → Low p → Fin (width i) → ℝ}
  {ε : ℝ}
open NearFour.Sweep (Seed)
variable {j : ℕ} {X : Type}
variable [NeZero p]


def Ready [Fact (Nat.Prime P)] (M : Measurements p P width)
    (a n j : ℕ) (axis : Fin r → Fin 3) (q : (i : Fin r) → Low p → Fin (width i) → ℝ)
    (D E : Point (ZMod p) → Prop) :=
  (∀ x, E x → D x) ∧ eps (density a r*n) ≤ pr E ∧ M.Valid a n axis q E ∧
  ∀ μ : Law (Point (ZMod p)), (∀ x, 0 < μ.mass x → E x) →
    ∃ z : Seed P, 99/100 ≤ μ.probability (M.good a n j axis z)

theorem experiment (hn : 2 ≤ n) (hd : eps (a*n) ≤ pr D)
    (hq : ∀ i, TrueLines D (axis i) (q i)) (hj : Fintype.card (Requests width) ≤ 2^j) :
    ∃ P : ℕ, sampleLength a r n j ≤ P ∧ ∃ hP : Fact (Nat.Prime P),
      let _ : Fact (Nat.Prime P) := hP
      ∃ (E : Point (ZMod p) → Prop) (M : Measurements p P width), Ready M a n j axis q D E := by
  obtain ⟨P,hp,hP,β,u,E,he,hm,h⟩ :=
    sequence_prime hn hd hq (Sharp.Select.eps_pos (n+10)) (sampleLength a r n j)
  let _ : Fact (Nat.Prime P) := hP
  obtain ⟨M,hM⟩ := collect (a:=a) (n:=n) (axis:=axis) (E:=E) (q:=q) (β:=β) (u:=u) h
  exact ⟨P,hp,hP,E,M,he,hm,hM,hM.test (by omega) hj hp⟩

#print axioms experiment

end Cyclic.Orders.Joint.Radix
end
