import OrdersResponseSample
import OrdersResponsePairs

/-! Choose the private boxes before sampling partners. One common
box for each seed is then fixed before the shift parameters. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Denom.Exact
open Cube (pr)
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]

theorem high_rows (P : X → Y → Prop) (μ : Law Y)
    (h : ∀ y, 99/100 ≤ pr (fun x => P x y)) :
    9/10 ≤ pr (fun x => 4/5 ≤ μ.probability (P x)) := by
  let f := fun x y => if P x y then (1:ℝ) else 0
  have he : 99/100 ≤ μ.avg (fun y => (Law.unif X).avg fun x => f x y) :=
    μ.le_avg fun y _ => h y
  rw [μ.avg_swap (Law.unif X)] at he
  let good := fun x => 4/5 ≤ μ.probability (P x)
  have hc (x) : μ.avg (fun y => f x y) ≤ (if good x then (1:ℝ) else 0)*(1/5)+4/5 := by
    change μ.probability (P x) ≤ _
    by_cases hx : good x
    · rw [if_pos hx]
      exact (μ.probability_le_one _).trans (by norm_num)
    rw [if_neg hx,zero_mul,zero_add]
    exact (not_le.mp hx).le
  have ht := he.trans ((Law.unif X).avg_mono (fun x _ => hc x))
  rw [Law.avg_add,Law.avg_const,Law.avg_mul] at ht
  change 99/100 ≤ pr good * (1/5)+4/5 at ht
  change _ ≤ pr good
  linarith

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℝ V]

def Included {k d e : ℕ} (P : Fin k → Fin d → V) (Y : Fin e → V) (n m : ℕ) : Prop :=
  ∀ v, (∀ j, IBox n (P j) v) → IBox m Y v

set_option maxHeartbeats 600000 in
theorem seeded (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {d : ℕ}, d ≤ A*(t^b)^3 →
    ∀ {D : Point H → Prop} {F : Point H → V}, Separate3 D F → eps (A*t^b) ≤ pr D →
    ∀ (μ : Law Y) (P : Y → Point H → Fin d → V),
    ∃ (r : Y → ℕ) (U : ∀ y, Fin (r y) → V)
      (E : Point H → Prop) (v : Fin (draws b) → Point H)
      (R S T : Fin (draws b) → H → H → V),
      (∀ y, r y ≤ C*(1+d*t)) ∧ retained (A*t^b) (draws b) ≤ pr E ∧
      (∀ j, Decomposition E F (v j) (R j) (S j) (T j)) ∧
      (∀ a, E a → ∀ j, D a ∧ D (a + v j)) ∧
      ∀ a, E a → 4/5 ≤ μ.probability (fun y =>
        Included (fun j => P y (a + v j)) (U y) (A*t^b) (t^b)) := by
  obtain ⟨C,N,hC,H₀⟩ := vector_capacity (V:=V) b hb A ha
  refine ⟨C,N,hC,?_⟩
  intro t ht hN d hd D F hs he μ P
  obtain ⟨L,inst,_,_,H₁⟩ := responses (draws b) hs he
  choose r U hr hU using fun y =>
    H₀ t ht hN (I:=Subtype L) hd (Nat.zero_le _) (fun x => P y x) (Fin.elim0 : Fin 0 → V)
  let W := fun (a : Fin (draws b) → Point H) y =>
    Included (fun i => P y (a i)) (U y) (A*t^b) (t^b)
  have hp : 9/10 ≤ pr (fun z : Fin (draws b) → Subtype L =>
      4/5 ≤ μ.probability (W (fun j => (z j).val))) := by
    refine high_rows (fun (z : Fin (draws b) → Subtype L) => W (fun j => (z j).val)) μ fun y =>
      (hU y).trans (Cube.pr_mono ?_)
    intro z hz f hf
    exact hz f (fun i => ⟨f,0,hf i,IBox.zero _ _,add_zero _⟩)
  obtain ⟨E,v,R,S,T,hE,hW,hT,hD⟩ := H₁ (fun a => 4/5 ≤ μ.probability (W a)) hp
  exact ⟨r,U,E,v,R,S,T,hr,hE,hT,hD,hW⟩

#print axioms high_rows
#print axioms seeded
end Cyclic.Orders.Joint.Response
end
