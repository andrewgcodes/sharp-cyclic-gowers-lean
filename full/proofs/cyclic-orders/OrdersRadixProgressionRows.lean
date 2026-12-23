import OrdersRadixWideRows

/-! Use one long signed progression and one optional shift.
The additional directions use a single digit each. The same orbit
also covers the reference with no extra shift. -/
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
open ArrayLift (digitLine liftLine liftLine_exact sampleLine depth_line lift_exponent)
open NearFour.Exact (center)
variable [NeZero p]
variable {I : Type} [Fintype I] {J D₀ : ℕ} {bits : I → ℕ}


open ArrayLift (trialDigits trialDigits_value selected)

def trialBits (m h : ℕ) : Fin (m+1) → ℕ := Fin.cons h (fun _ => 0)

lemma trial_sum (m h : ℕ) : ∑ i, trialBits m h i = h := by
  rw [Fin.sum_univ_succ]
  simp [trialBits]

lemma trial_fits {q : ℤ} {h : ℕ} (hq : q.natAbs ≤ 2^h)
    (o : Option (Fin m)) (i : Fin (m+1)) :
    (trialDigits q o i).natAbs ≤ 2^(trialBits m h i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [trialDigits,trialBits,Fin.cons_zero] using hq
  simp only [trialDigits,trialBits,Fin.cons_succ]
  split <;> simp

theorem FamilyRows.progression (Q : FamilyRows U C L K H axis S) (hn : 1 ≤ n)
    (hm : m ≤ J*n) (D₀ : ℕ) (b g : Point (ZMod p)) (w : Fin m → Point (ZMod p)) :
    ∃ e ≤ (D₀+(J+1))*n, ∃ c : Fin e → Point (ZMod p),
      ∃ R : PeriodicFamily Q.family (D₀+(J+1)) (offsetLift b c),
      ∀ (N : ℕ) [NeZero N] (v : ZMod N →+ Point (ZMod p)) (x y : ZMod N),
      PeriodicNear R v L x y → ∀ q : ℤ, q.natAbs ≤ 2^(D₀*n^2) → ∀ o : Option (Fin m),
        let s := b + q • g + selected w o
        S (s+v x) → S (s+v y) → Q.label (s+v x) = Q.label (s+v y) →
        RowsClose H axis (s+v x) (s+v y) := by
  have hi : Fintype.card (Fin (m+1)) ≤ (J+1)*n := by
    rw [Fintype.card_fin,add_mul,one_mul]
    omega
  obtain ⟨e,he,c,R,hr⟩ := Q.wide_rows (D₀:=D₀) hn hi (trial_sum m (D₀*n^2)).le
    b (Fin.cons g w)
  refine ⟨e,he,c,R,?_⟩
  intro N _ v x y h q hq o
  have ht : wideOffset b (Fin.cons g w) (trialDigits q o) = b + q • g + selected w o :=
    trialDigits_value b g w q o
  simpa only [ht] using hr N v x y h (trialDigits q o) (trial_fits hq o)

#print axioms trial_sum
#print axioms trial_fits
#print axioms FamilyRows.progression

end Cyclic.Orders.Joint.Radix
end
