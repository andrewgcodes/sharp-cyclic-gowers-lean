import OrdersNetworkReverseBox
import OrdersControlReverseChain
import OrdersDescentReverseBase

/-! Stage, upper face and integral capture. Every bit enlargement occurs
outside the density exponent. The two prime thresholds are chosen
before either the input model or the actual dyadic density. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j a b n L M d t : ℕ}
namespace Recovery
variable {A S : H → Prop} {q : H → ℝ}

def FaceEvent (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → n ≤ L → ∀ {T : Domain p a b → Domain p a b → ℝ}
      {A : Domain p a b → Prop} {E : Params k (Domain p a b) → Prop},
    Choice j L T → eps n ≤ Cube.pr E → (∀ c, E c → inside A c) → ReverseStage k j L T E →
      ∃ d ≤ L, ∃ F : Fin d → Domain p a b → ℝ, (∀ i, NP j L (F i)) ∧
        eps (n+1) ≤ Cube.pr (event (k:=k-j) A T
          (Thick (npBalls _ (j-1) (L^C)) (L^C) (IBox (L^C) F)))

lemma either_event (h : 1 ≤ j → FaceEvent k j a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → n ≤ L → ∀ {T : Domain p a b → Domain p a b → ℝ}
        {A : Domain p a b → Prop} {E : Params k (Domain p a b) → Prop},
      Choice j L T → eps n ≤ Cube.pr E → (∀ c, E c → inside A c) → ReverseStage k j L T E →
        Capturable k j L C n A T := by
  by_cases hj : j = 0
  · subst j
    refine ⟨1,le_rfl,fun _ _ => ⟨0,?_⟩⟩
    intro n p _ _ _ T A E _ hE hi hs
    exact ⟨fun _ => reverse_event_zero hE hi hs, fun h => by omega⟩
  obtain ⟨C,hC,h⟩ := h (by omega)
  refine ⟨C,hC,fun L hL => ?_⟩
  obtain ⟨P,hP⟩ := h L hL
  refine ⟨P,?_⟩
  intro n p _ hp hn T A E hT hE hi hs
  exact ⟨fun h => (hj h).elim, fun _ => hP hp hn hT hE hi hs⟩

def large (k u v L : ℕ) := (L^(u+1))^v + L^(u+1) + k + 1

lemma large_growth (k u v c : ℕ) : Growth (fun L => (large k u v L ^ (c+1))^4) :=
  (((((Growth.base.pow (u+1)).pow v).add (Growth.base.pow (u+1))).add
    (Growth.const k)).add (Growth.const 1) |>.pow (c+1)).pow 4

theorem capture (hk : j+2 ≤ k) (hs : ReverseRun k j a b)
    (hf : 1 ≤ j → FaceEvent k j a b) (hi : IntegralHeight (k-j)) :
    Capture k j a b := by
  obtain ⟨u,hu,hstage⟩ := hs
  obtain ⟨v,_,hevent⟩ := either_event hf
  obtain ⟨c,hc,hint⟩ := hi
  obtain ⟨w,hw⟩ := large_growth k u v c
  let C := c*(u+1)+w
  have hC : 1 ≤ C := Nat.le_trans (Nat.mul_pos hc (Nat.succ_pos _)) (Nat.le_add_right _ _)
  refine ⟨C,hC,?_⟩
  intro L hL
  let J := L^(u+1)
  have hJ : L ≤ J := Nat.le_self_pow (by omega) _
  obtain ⟨P,hP⟩ := hstage L hL
  obtain ⟨Q,hQ⟩ := hevent J (hL.trans hJ)
  refine ⟨max P Q,?_⟩
  intro n p _ hp hn hnl A q hex h
  obtain ⟨N,T,hN,hT,he⟩ := h
  obtain ⟨E,hsub,hdens,hst⟩ :=
    hP ((le_max_left _ _).trans hp) hn hnl hN hT hex (fun x hx =>
      (congrArg alt (funext fun z => (he (slot z x) (hx.1 z)).symm)).trans hx.2)
  have hun : u*n ≤ J := product_budget hnl hL u
  have hev := hQ ((le_max_right _ _).trans hp) hun (A:=A) (hT.mono hJ)
    hdens (fun x hx => (hsub x hx).1)
    (hst.mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ u)))
  let M := large k u v L
  have hm : M = J^v + J + k + 1 := rfl
  obtain ⟨S,hS,hpS,hr⟩ := capture_event hk hc hint (hn.trans (Nat.le_mul_of_pos_left _ hu))
    hun (M:=M) (by omega) (by omega) (by omega) (hN.mono hJ) (hT.mono hJ) he hev
  refine ⟨S,hS,(eps_le ?_).trans hpS,hr.mono ((hw L hL).trans ?_)⟩
  · apply le_trans _ (Nat.mul_le_mul_right n (Nat.le_add_right (c*(u+1)) w))
    rw [mul_assoc,add_mul,one_mul]
    exact Nat.mul_le_mul_left c (by omega)
  · exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)

theorem recurse (hk : j+2 ≤ k)
    (hs : ∀ i ≤ j, ReverseRun k i a b)
    (hf : ∀ i ≤ j, 1 ≤ i → FaceEvent k i a b)
    (hi : ∀ t, 2 ≤ t → t ≤ k → IntegralHeight t) : Reverse k j a b := by
  induction j with
  | zero => exact terminal (capture hk (hs 0 le_rfl) (hf 0 le_rfl) (hi _ (by omega) (by omega)))
  | succ j ih =>
    have hc := capture hk (hs _ le_rfl) (hf _ le_rfl) (hi _ (by omega) (by omega))
    exact combine (step (by omega) hc)
      (ih (by omega) (fun i h => hs i (by omega)) (fun i h => hf i (by omega)))

#print axioms capture
#print axioms recurse
end Recovery
end Cyclic.Orders.Agreement
end
