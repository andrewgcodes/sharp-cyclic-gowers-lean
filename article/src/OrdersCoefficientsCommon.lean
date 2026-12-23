import OrdersCoefficientsShared
import OrdersReturnMetricPairTags
import OrdersReturnMetricPrepare
import OrdersOrderedMetricResolve
import OrdersRectMetricLift

/-! The common-input theorem for split tables, equation (5). Only
one partner and one prototype are frozen. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
variable {m r t L n d e k c : ℕ} {A : Finset V} {P : Fin e → V} {B : Balls V}

namespace Shared

theorem select (h : PairAt m r c) (hc : 1 ≤ c) (hB : Short.Lift.Stable B)
    (hn : 2 ≤ n) (hl : n ≤ L) (hd : e ≤ L)
    (hA : A.card ≤ 2^L) (hP : ∀ i, Uses L A (P i))
    {F : H → Tab m r H V} (hF : Prepared m r n L B t A P F)
    {n' L' t' : ℕ} (hn' : rate c*n ≤ n') (hl' : budget c L ≤ L')
    (ht' : budget c L*t ≤ t') :
    ∃ (e' j : ℕ) (W : Fin e' → V) (T : Tab m r H (Fin j → ℚ))
      (S : H → Prop) (M : H → (Fin j → ℚ) →ₗ[ℚ] V),
      Eq5 B A t' n' L' F W T S M := by
  obtain ⟨hF,G,hG,hpal⟩ := hF
  choose X M hx hm hfit using fun a => (hF a).pad
  let J := room c L
  have hJ : L ≤ J := (show L ≤ 8*L by omega).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨k,W,E,hk,hW,hE,hgood⟩ := Net.global hB (hn.trans (hl.trans hJ)) hJ (hd.trans hJ)
    (hA.trans (Nat.pow_le_pow_right (by decide) hJ)) (fun i => (hP i).mono hJ)
    (fun a => (hm a).mono hJ) (J*(5*t))
  obtain ⟨b,hb⟩ := Network.Common.fixed_partner E hE
  choose idx hi using hpal
  have hdens : eps 1 ≤ pr (fun a => ¬E (a,b)) := by simpa [eps] using hb
  obtain ⟨i,hs⟩ := Return.pigeon (fun a => ¬E (a,b)) (fun a => idx a b) hdens
  let S := fun a => ¬E (a,b) ∧ idx a b = i
  obtain ⟨j,T,N,hj,hT,_,hN⟩ := hG i
  have ha (a : H) : ∃ D : (Fin j → ℚ) →ₗ[ℚ] V, Columns (budget c L) A D ∧
      (S a → Err m r (rate c*n) (Thick B (budget c L*t) (RBox (budget c L) (Fin.append P W)))
        (F a - fun p x z => D (T p x z))) := by
    by_cases hS : S a
    · have he := hi a b
      rw [hS.2] at he
      obtain ⟨D,hD,hD'⟩ := first h hn hl hB X M F hx hm hfit (G i) hj hT hN he
        (hgood a b hS.1)
      exact ⟨D,hD,fun _ => hD'⟩
    · exact ⟨0,fun _ => Uses.zero _ _,fun hh => (hS hh).elim⟩
  choose D hD hD' using ha
  have hr : 2*n ≤ rate c*n := Nat.mul_le_mul_right _ (by unfold rate; omega)
  have hnn : n ≤ n' := by omega
  have h₁ : L + Net.bound J ≤ L' := by
    apply le_trans _ hl'
    unfold budget J
    omega
  have hLL : L ≤ L' := by omega
  have hJJ : J ≤ L' := (Nat.le_add_left _ _).trans hl'
  refine ⟨_,j,Fin.append P W,T,S,D,hj.trans hLL,(Nat.add_le_add hd hk).trans h₁,?_,
    hT.mono hnn hLL,fun a => (hD a).mono hl',(eps_le (by omega : 1+n ≤ n')).trans hs,?_,?_⟩
  · intro v
    induction v using Fin.addCases with
    | left u => rw [Fin.append_left]; exact (hP u).mono hLL
    | right u => rw [Fin.append_right]; exact (hW u).mono hJJ
  · intro a ha
    exact (hD' a ha).mono hn' (fun _ hx => hx.mono ht' (fun _ hy => hy.mono hl'))
  · let ι := Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hnn)
    have hinj : Function.Injective ι := Fin.castLE_injective _
    refine ⟨fun a => G (Function.invFun ι a),fun x y => ⟨ι (idx x y),?_⟩⟩
    dsimp only
    rw [Function.leftInverse_invFun hinj]
    have ht : t ≤ t' :=
      (Nat.le_mul_of_pos_left _ (by unfold budget; omega : 0 < budget c L)).trans ht'
    exact (hi x y).mono hnn (fun _ h => h.mono ht (fun _ hy => (hy.left W).mono hLL))

end Shared

theorem common (m r : ℕ) (ih : TableReturn m r) :
    ∃ c : ℕ, 1 ≤ c ∧ CommonAt m r c := by
  obtain ⟨a,ha,hprep⟩ := Return.Metric.prepare m r (Rect.Metric.lift m r ih (resolve m r))
  obtain ⟨b,hb,hpair⟩ := Return.Metric.pair m r
  obtain ⟨w,hw⟩ := Shared.growth b
  let C := Shared.rate b*a + (a*w+a)
  refine ⟨C,by unfold C Shared.rate; nlinarith,?_⟩
  intro n L t d hn hl hd H V _ _ _ _ B hB A F P hA hF hP h
  have h₀ : a*n ≤ L^a := by
    apply (Nat.mul_le_mul_left _ hl).trans
    rw [mul_comm]
    exact Nat.mul_le_pow (by omega) _
  have h₂ := hn.trans (Nat.le_mul_of_pos_left _ ha)
  have h₃ := hl.trans (Nat.le_self_pow (by omega : a ≠ 0) L)
  have hL : L ≤ L^a := Nat.le_self_pow (by omega) _
  have hstep := hprep hn hl hd B hB A F P hA hF hP h
  have hh : Shared.budget b (L^a) * L^a ≤ L^C := by
    apply (Nat.mul_le_mul_right _ (hw _ (hn.trans h₃))).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  exact Shared.select hpair hb hB h₂ h₀ (hd.trans hL)
    (hA.trans (Nat.pow_le_pow_right (by decide) hL))
    (fun i => Uses.of_mem (by omega) (hP i)) hstep
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < L^a)).trans hh)
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hh)

#print axioms Shared.select
#print axioms common
end Cyclic.Orders.Coefficients
end
