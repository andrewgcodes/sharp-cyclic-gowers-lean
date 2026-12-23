import OrdersFibreCombine

/-! The global metric theorem for arbitrary fixed arity. The prime
threshold is chosen before the exponent, group, metric, radius and
input labels. The result uses the original integral box convention. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

variable {r : ℕ}

def UnitResult (r : ℕ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ N : ℕ, ∀ {p e : ℕ} [Fact (Nat.Prime p)],
    N ≤ p → ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V],
    (∀ x : H, p^e • x = 0) → ∀ (B : Balls V), Short.Lift.Stable B →
    ∀ (D : Finset V), D.card ≤ 2^n → ∀ f : H → V, Sums B D r f → output B D r (n^C) f

omit [Module ℚ V] in
lemma one_step_aux (f : H → V) (s : Fin 0 → H) (x : H) :
    stepsAt f (s,x) = f x := by
  rw [stepsAt,alt,sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp [slot, Gowers.vertex]
  · intro w _ hw
    exact (hw (Subsingleton.elim _ _)).elim

omit [Module ℚ V] in
lemma one_step (f : H → V) (c : Params 1 H) :
    stepsAt f c = f c.2 - f (c.2 + c.1 0) := by
  rw [steps_succ, one_step_aux, one_step_aux]

theorem base : UnitResult 1 := by
  refine ⟨1,fun n hn => ⟨0,?_⟩⟩
  intro p e _ _ H V _ _ _ _ _ B _ D _ f h
  have ha (x : H) : ∃ z ∈ D, B.near 1 (f 0 - f x - z) := by
    simpa only [one_step,zero_add] using h (fun _ => x,0)
  choose z hz he using ha
  let T := fun x => -z x
  rw [pow_one]
  refine ⟨T,0,Fin.elim0,Nat.zero_le _,fun i => i.elim0,
    fun x => (Uses.mem (hz x)).neg.mono (by omega),fun u => ?_⟩
  apply Close.of_near
  apply B.mono hn
  have hh := B.minus (he (u.2 + u.1 0)) (he u.2)
  rw [one_step,Pi.sub_apply,Pi.sub_apply]
  unfold T
  convert hh using 1
  abel

lemma finish (hu : UnitResult r) : CoarseGlobal r := by
  obtain ⟨c,hc⟩ := hu
  have h := Growth.base.add (Growth.base.pow c)
  obtain ⟨C,hC⟩ := h.add ((h.add (Growth.const 1)).pow 17)
  refine ⟨C+1,by omega,fun n hn => ?_⟩
  obtain ⟨N,hN⟩ := hc n hn
  refine ⟨N,?_⟩
  intro p e t hp hlarge H V _ _ _ _ hann B hB D hD f hf
  have hs : Sums (B.scaled t) D r f := by
    intro u
    obtain ⟨z,hz,he⟩ := hf u
    exact ⟨z,hz,show B.near (t*1) _ from by rw [mul_one]; exact he⟩
  obtain ⟨T,d,P,hd,hP,hT,he⟩ := hN hlarge hann (B.scaled t)
    (LinearLift.scaled hB t) D hD f hs
  have hb := (hC n hn).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ C))
  change n+n^c+(n+n^c+1)^17 ≤ n^(C+1) at hb
  have hl : n^c ≤ n^(C+1) := by omega
  refine ⟨T,d,P,hd.trans hl,?_,fun i => (hP i).mono hl,fun x => (hT x).mono hl,fun u => ?_⟩
  · obtain ⟨S,hS,huses⟩ := Uses.alphabet (by omega : 2 ≤ n+n^c)
      (hD.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n (n^c))))
    exact (card_values T S (fun x => huses _ ((hT x).mono (Nat.le_add_left _ _)))).trans
      (hS.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · obtain ⟨x,hx,hy⟩ := (he u).mono hl
    rw [Nat.mul_comm _ t]
    exact ⟨x,hx,hy⟩

lemma advance (m : ℕ) (hm : 1 ≤ m) (ih : CoarseGlobal m) : UnitResult (m+1) := by
  obtain ⟨a,ha⟩ := near_rem m
  obtain ⟨R,hR⟩ := lower m ih a
  obtain ⟨K,_,hK⟩ := all_axes m hm
  obtain ⟨c,hc⟩ := output.diagonal m
  have h₁ := Growth.const 1
  have h₂ := Growth.base.pow K
  have h₃ := Growth.base.pow R
  have h₄ := h₂.add ((Growth.const c).mul (h₂.add h₁))
  obtain ⟨C,hC⟩ := ((((h₃.add h₃).add h₁).add h₄).add h₁).add (Growth.const (signBits m))
  refine ⟨C,fun n hn => ?_⟩
  obtain ⟨N,hN⟩ := hR n hn
  obtain ⟨M,hM⟩ := hK n hn
  refine ⟨max N M,?_⟩
  intro p e hp hlarge H V _ _ _ _ hann B hB D hD f hf
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp hlarge
  have hrem := hN h₅ hann B hB D hD (rem m f) (ha hB hf)
  have hall := hM h₆ hann B hB D hD (raw f) hf.partial
  exact (hrem.recover (hc hall) hB).mono (hC n hn)

end Coarse

theorem coarse_global (r : ℕ) (hr : 1 ≤ r) : CoarseGlobal r := by
  induction r with
  | zero => omega
  | succ m ih =>
    apply Coarse.finish
    by_cases h : 1 ≤ m
    · exact Coarse.advance m h (ih h)
    · rw [show m = 0 by omega]
      exact Coarse.base

#check coarse_global
#print axioms Coarse.advance
#print axioms coarse_global
end Cyclic.Orders.Agreement
end
