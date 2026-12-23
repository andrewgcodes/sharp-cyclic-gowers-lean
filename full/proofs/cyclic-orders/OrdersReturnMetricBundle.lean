import OrdersReturnMetricRestore
import OrdersCoefficientsTable
import OrdersNetworkUses

/-! Combine the input, comparison and inductive boxes with the
columns of the single frozen readout. All four lists are accounted
for in the original alphabet. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Sharp Ordered Coefficients
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k L d t : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Denom.Exact
variable {e j a b q : ℕ}

omit [Module ℚ V] in
lemma append_uses {A : Finset V} {P : Fin d → V} {W : Fin e → V}
    (hp : ∀ i, Uses q A (P i)) (hw : ∀ i, Uses q A (W i)) :
    ∀ i, Uses q A (Fin.append P W i) := by
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hp i
  | right i => rw [Fin.append_right]; exact hw i

omit [Module ℚ V] in
lemma left_box (W : Fin e → V) {P : Fin d → V} {v : V}
    {B : Balls V} (h : Thick B t (RBox q P) v) :
    Thick B t (RBox q (Fin.append P W)) v := h.mono le_rfl (fun _ hy => hy.left W)

def out (m n q : ℕ) := 4*q + (q+1)*(finishCost m*n)

theorem bundle (hn : 2 ≤ n) (B : Balls V) (A : Finset V)
    {P : Fin d → V} {W : Fin e → V} {U : Fin a → V}
    (hd : d ≤ q) (he : e ≤ q) (ha : a ≤ q) (hj : j ≤ q)
    (hp : ∀ i, Uses q A (P i)) (hw : ∀ i, Uses q A (W i)) (hu : ∀ i, Uses q A (U i))
    {F : Tab (m+1) r H V} (hF : Table (m+1) r n L (Thick B (q*t) (RBox q P)) F)
    {G : Tab m (r+1) H V} (hG : Err m (r+1) n (Thick B (q*t) (RBox q U)) G)
    {T : Tab m r H (Fin j → ℚ)} (hT : Ordered.B m r n T)
    (hs : ∀ p x z, Short.SmallVec (2^q) (T p x z))
    (M : H → (Fin j → ℚ) →ₗ[ℚ] V) (S : H → Prop)
    (hM : ∀ a, Columns q A (M a))
    (h₀ : ∀ a, S a → Err m r n (Thick B (q*t) (RBox q W))
      (slice F a - fun p x z => M a (T p x z)))
    (h : eps n ≤ pr (fun z : Steps m H × H =>
      S z.2 ∧ ∀ x y, G z.1 x (Fin.cons z.2 y) = M z.2 (T z.1 x y))) :
    ∃ (d' : ℕ) (Y : Fin d' → V), d' ≤ out m n q ∧ (∀ i, Uses (out m n q) A (Y i)) ∧
      Err (m+1) r (finishCost m*n)
        (Thick B (out m n q*t) (RBox (out m n q) Y)) F := by
  obtain ⟨a₀,_,hreturn⟩ := restore hn hG hT M S h
  let J := fun i => M a₀ (Pi.single i 1)
  let Y := Fin.append (Fin.append (Fin.append P W) U) J
  let C := combined B (q*t) q Y
  have hC {v} (hv : Thick B (q*t) (RBox q Y) v) : C.near n v :=
    C.mono (by omega : 1 ≤ n) (to_combined hv)
  have hk (p x z) : C.near n (M a₀ (T p x z)) := by
    apply hC
    apply thick_right
    refine ⟨_,?_,by rw [sub_self]; exact B.zero _⟩
    rw [map_columns]
    exact Short.box_eval (hs p x z) J
  have hr := hreturn C (fun _ hv => hC (left_box J (thick_right _ hv))) hk
    (hF.mono le_rfl le_rfl (fun _ hv => hC (left_box J (left_box U (left_box W hv)))))
    (fun a ha => (h₀ a ha).mono le_rfl (fun _ hv =>
      hC (left_box J (left_box U (thick_right P hv)))))
  have h1 : 4*q ≤ out m n q := Nat.le_add_right _ _
  have h2 : (q+1)*(finishCost m*n) ≤ out m n q := Nat.le_add_left _ _
  have hY : ∀ i, Uses q A (Y i) :=
    append_uses (append_uses (append_uses hp hw) hu) (hM a₀)
  refine ⟨_,Y,by omega,fun i => (hY i).mono (by omega),hr.mono le_rfl ?_⟩
  intro v hv
  have h' : finishCost m*n*q ≤ out m n q := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans h2
  exact (from_combined hv).mono (by rw [← mul_assoc]; exact Nat.mul_le_mul_right t h')
    (fun _ hy => hy.mono h2)

#print axioms bundle
end Cyclic.Orders.Return.Metric
end
