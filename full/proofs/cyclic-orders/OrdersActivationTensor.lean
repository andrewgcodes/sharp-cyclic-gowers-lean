import OrdersActivationReduction
import OrdersActivationMix

/-! Whenever the ordinary tensor vanishes, the word of the
actual hidden lifts is integral. Cancelling the additional
coarse term then recovers the original word, with its given
scalar multiplier. -/
noncomputable section
namespace Cyclic.Orders.Joint.Activation
open Finset
open Menu (eval cost)
open Denom.Exact (IBox ev)
open NearFour.Exact (sums sums_iff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X V G I J : Type} [AddCommGroup V] [AddCommGroup G]
  {k b n d m : ℕ}
open NearFour (Vec)
open Menu (Integral Bounded Index)
variable {p r s : ℕ} [Module ℝ V]
  {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}
  (M : Menu.Plane p r s d n A q) [Fintype I]

theorem evaluate_lifts (f : I → ZMod p × ZMod p) (w : I → ℤ) (hw : cost w ≤ 2^b)
    (hf : ∀ i, w i ≠ 0 → A (f i)) (ht : eval (M.T ∘ f) w = 0) :
    ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^(b+n)) ∧
      (∀ i, (z i:ℝ) = eval (Function.uncurry M.E ∘ f) w i) ∧
      eval (Function.uncurry q ∘ f) w = ev M.U z := by
  let F := Function.uncurry M.E ∘ f
  let L := M.model 0 (Fin.elim0 : Fin 0 → Index r s → ℝ)
  have he : Bounded (b+n) (eval F w) :=
    Menu.eval_bounded (fun i hi => M.bounded _ _ (hf i hi)) hw
  have h₀ (i) (hi : w i ≠ 0) : Integral (F i - L.Q (M.T (f i))) ∧
      Function.uncurry q (f i) = L.read (M.T (f i),F i) := by
    obtain ⟨ha,hb⟩ := Menu.encoded M.P M.Q M.U 0
      (Fin.elim0 : Fin 0 → Index r s → ℝ) (M.residue _ _ (hf i hi))
    exact ⟨ha,(M.value _ _ (hf i hi)).trans hb.symm⟩
  have hi : Integral (eval F w - L.Q (eval (M.T ∘ f) w)) := by
    rw [← Menu.eval_map,← Menu.eval_sub]
    exact Menu.eval_integral fun i h => (h₀ i h).1
  rw [ht,map_zero,sub_zero] at hi
  obtain ⟨z,hz,hz'⟩ := Menu.int_vector hi he
  refine ⟨z,hz,hz',?_⟩
  let T := fun i => (M.T (f i),F i)
  rw [Menu.eval_eq (f:=Function.uncurry q ∘ f) (g:=fun i => L.read (T i)) w
      (fun i h => (h₀ i h).2),Menu.eval_map]
  have e : eval T w = (eval (M.T ∘ f) w,eval F w) := by
    apply Prod.ext <;> simp [T,eval,Prod.fst_sum,Prod.snd_sum]
  rw [e,ht]
  change Menu.read M.P 0 + ∑ i, eval F w i • M.U i = _
  rw [Menu.read_zero,zero_add,ev]
  exact sum_congr rfl fun i _ => by rw [← hz',Int.cast_smul_eq_zsmul]

theorem original (f : I → ZMod p × ZMod p) (w : I → ℤ) (hw : cost w ≤ 2^b)
    (hf : ∀ i, w i ≠ 0 → A (f i)) (ht : eval (M.T ∘ f) w = 0)
    (q₀ L : I → V) (c : ℕ) (hc : ∀ i, w i ≠ 0 → c • q₀ i = q (f i).1 (f i).2 + L i)
    (hl : eval L w = 0) :
    ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^(b+n)) ∧
      (∀ i, (z i:ℝ) = eval (Function.uncurry M.E ∘ f) w i) ∧
      c • eval q₀ w = ev M.U z := by
  obtain ⟨z,hz,hz',he⟩ := evaluate_lifts M f w hw hf ht
  refine ⟨z,hz,hz',?_⟩
  have heq : eval (fun i => c • q₀ i) w = eval (Function.uncurry q ∘ f) w + eval L w := by
    rw [Menu.eval_eq (g:=fun i => (Function.uncurry q ∘ f) i + L i) w hc]
    simp only [eval,smul_add,sum_add_distrib]
  rwa [scale,hl,add_zero,he] at heq

#print axioms original
end Cyclic.Orders.Joint.Activation
end
