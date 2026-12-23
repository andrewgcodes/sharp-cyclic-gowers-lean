import OrdersLowerFillDifference
import OrdersLowerFillCost

/-! Descent to one argument. The bit budget increases by three per
level, two for the carry estimates and one for recombining increments.
The sign is reversed at each descent to keep the base positive. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {b n N D : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V] {B : Balls V}
  (hB : Short.Lift.Stable B)

include hB

theorem descend {R : Table b (n+2) V} (h : Rule B D (N+2) R) (hz : Normal B D (N+2) R) :
    ∃ P : Table b (n+1) V, Fits B (phaseCost b N (n+1)*D) N R P ∧
      Rule B ((2*phaseCost b N (n+1)+1)*D) N P ∧
      Normal B ((2*phaseCost b N (n+1)+1)*D) N P := by
  obtain ⟨Q,hQ⟩ := integrate hB h
  have hf : Fits B (phaseCost b N (n+1)*D) N R (symmetrize Q) := by
    rw [phaseCost,Nat.mul_assoc]
    exact hQ.average hB h.sym
  have hr := hf.rule h.sym (symmetrize_sym _)
  have hn := hf.normal (T := D) (fun x hx => hz x (hx.up (by omega)))
  refine ⟨_,hf,⟨hr.sym,?_⟩,?_⟩
  · intro x i hx a c d ha hc hd
    exact B.mono (by nlinarith) (hr.coc x i hx a c d ha hc hd)
  intro x hx
  exact B.mono (by nlinarith) (hn x hx)

theorem base_primitive (j N : ℕ) (R : Table b (j+1) V)
    (h : Rule B D (N+3*j) R) (hz : Normal B D (N+3*j) R) :
    ∃ f : L b → V, ∀ x : Args b (j+1), Row N x →
      B.near (baseCost b j N * D) (R x - cube f x 0) := by
  induction j generalizing N D with
  | zero =>
    refine ⟨fun x => -R (push x 0),fun x _ => ?_⟩
    obtain ⟨a,y,rfl⟩ : ∃ a y, x = push a y := ⟨_,_,(push_tail x).symm⟩
    have hy : y = 0 := Subsingleton.elim _ _
    rw [hy,cube_one,baseCost,one_mul]
    refine change_near (hz 0 (fun _ => box_zero)) ?_
    abel
  | succ j ih =>
    let M := N+1+3*j
    have he : N+3*(j+1) = M+2 := by unfold M; omega
    rw [he] at h hz
    obtain ⟨P,hfit,hp,hp₀⟩ := descend hB h hz
    obtain ⟨f,hf⟩ := ih (N+1) P hp hp₀
    refine ⟨-f,?_⟩
    intro x hx
    obtain ⟨a,y,rfl⟩ : ∃ a y, x = push a y := ⟨_,_,(push_tail x).symm⟩
    obtain ⟨c,t,rfl⟩ : ∃ c t, y = push c t := ⟨_,_,(push_tail y).symm⟩
    have ha : Box N a := hx 0
    have hy : Row N (push c t) := by simpa only [tail_push] using hx.tail
    have hc : Box N c := hy 0
    have ht : Row N t := by simpa only [tail_push] using hy.tail
    have ht' := ht.up (Nat.le_succ N)
    have hsum := hf (push (a+c) t) (box_cons (ha.add hc) ht')
    have h₁ := hf (push a t) (box_cons (ha.up (by omega)) ht')
    have h₂ := hf (push c t) (box_cons (hc.up (by omega)) ht')
    have hNM : N ≤ M := by unfold M;omega
    have he' := hfit.root (ht.up hNM) (ha.up hNM) (hc.up hNM)
    rw [cube_delta,baseCost]
    refine B.mono ?_ (change_near (B.minus (B.minus (B.minus hsum h₁) h₂) he') ?_)
    · unfold M; exact le_of_eq (by ring)
    simp only [firstPair,delta]
    abel

#print axioms descend
#print axioms base_primitive
end Cyclic.Orders.Agreement.Primitive
end
