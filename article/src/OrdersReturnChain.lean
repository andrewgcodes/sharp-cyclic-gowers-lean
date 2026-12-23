import OrdersReturnMixed
import OrdersReturnRestore
import OrdersOrderedTransfer
import OrdersDrop
import OrdersRect

/-! Ordered sparse rank. Induct first on total arity and then, at fixed
arity, on the length of the ordered prefix. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Ordered Module
variable {K j : ℕ} {U : Type} [AddCommGroup U] [Module ℚ U]

def cross (m : ℕ) := transCost m * 4802

lemma cross_bound (m n : ℕ) : n+n ≤ cross m*n := by
  rw [cross,mul_assoc]
  exact le_trans (by omega : n+n ≤ 4802*n) (Nat.le_mul_of_pos_left _ (transCost_pos m))

lemma across (hn : 2 ≤ n) {T : Tab m r H U} (hT : B m r n T)
    (N N' N'' : H → U →ₗ[ℚ] V) (u : H) (S : H → Prop)
    (h : eps n ≤ pr (fun y : Steps m H × H × H => S y.2.1 ∧ D r n (fun z x =>
      (N y.2.1 + N' y.2.2 + N'' (u-y.2.1-y.2.2)) (T y.1 x z)))) :
    ∃ G : Tab m (r+1) H V, B m (r+1) (cross m*n) G ∧
      eps (cross m*n) ≤ pr (fun q : Steps m H × H =>
        S q.2 ∧ ∀ x z, G q.1 x (Fin.cons q.2 z) = N q.2 (T q.1 x z)) := by
  obtain ⟨G,hG,hg⟩ := mixed_bottom hn hT N N' N'' u S h
  rw [cross,mul_assoc]
  exact B.transpose (by omega : 1 ≤ 4802*n) (hT.mono (by omega)) N
    (fun _ => S) G hG hg

lemma pay_step [FiniteDimensional ℚ V] {C R : ℕ} (hc : 1 ≤ C) (hr : 1 ≤ R)
    (hn : 2 ≤ n) (hk : 1 ≤ K) (ih : Drop.Lower m (r+1) K)
    {F : Tab (m+1) r H V} (hF : B (m+1) r n F)
    (h : Drop.Result C n F)
    (rect : ∀ {t d : ℕ}, 2 ≤ t → ∀ {U Z : Type}
      [AddCommGroup U] [Module ℚ U] [AddCommGroup Z] [Module ℚ Z]
      {T : Tab m r H U} {A : H → Prop} {M : H → U →ₗ[ℚ] V},
      B m r t T → Drop.Controls Z t d T A M → Rect.Output (R*t) d T A M) :
    let j := cross m*(R*(C*n))
    ∃ L : V →ₗ[ℚ] V,
      cost L ≤ 5*C*n^(m+r+2) + restoreCost m K*j^(m+r+2) ∧
      E (m+1) r (restoreCost m K*j) (fun p x z => L (F p x z)) := by
  obtain ⟨P,hP,U,Z,_,_,_,_,_,_,T,A,M,hU,hT,ha,⟨g⟩⟩ := h
  have hn' : n ≤ C*n := Nat.le_mul_of_pos_left n hc
  have ht : C*n ≤ R*(C*n) := Nat.le_mul_of_pos_left _ hr
  have hd := cross_bound m (R*(C*n))
  obtain ⟨Q,hQ,T',ht',_,N,N',N'',u,S,hs,hp⟩ := rect (hn.trans hn') hT g
  obtain ⟨G,hG,hg⟩ := across ((hn.trans hn').trans ht) ht' N N' N'' u S hp
  let L := Q.comp P
  let j := cross m*(R*(C*n))
  have hcmp (a) (ha' : S a) : E m r j
      (fun p x z => L (F (Fin.cons a p) x z) - N a (T' p x z)) := by
    obtain ⟨hm,he⟩ := hs a ha'
    have hh := ((ha a hm).map Q).add he
    have heq : (fun p x z => Q (P (F (Fin.cons a p) x z) - M a (T p x z))) +
        (fun p x z => Q (M a (T p x z)) - N a (T' p x z)) =
        (fun p x z => L (F (Fin.cons a p) x z) - N a (T' p x z)) := by
      funext p x z
      simp only [Pi.add_apply,map_sub,L,LinearMap.comp_apply,sub_add_sub_cancel]
    rw [heq] at hh
    exact hh.mono (by unfold j; omega)
  have hu : finrank ℚ U ≤ j^(m+r+1) := by
    apply hU.trans
    have hh : C ≤ C^(m+r+1) := Nat.le_self_pow (by omega) C
    refine (Nat.mul_le_mul_right (n^(m+r+1)) hh).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by unfold j; omega) _
  obtain ⟨J,hJ,hE⟩ := restore (by unfold j; omega : 2 ≤ j) hk ih
    ((hF.map L).mono (by unfold j; omega)) (ht'.mono (by unfold j; omega)) hu N S hcmp hG hg
  refine ⟨J.comp L,(Drop.composeCost L J).trans (Nat.add_le_add ?_ hJ),hE⟩
  apply ((Drop.composeCost P Q).trans (Nat.add_le_add hP hQ)).trans
  rw [mul_assoc]
  omega

lemma grow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lo : Drop.Lower m r a) (hi : Drop.Lower m (r+1) b) :
    ∃ c : ℕ, 1 ≤ c ∧ Drop.Lower (m+1) r c := by
  obtain ⟨C,hc,h⟩ := Drop.reduce m r a ha lo
  obtain ⟨R,hr,rect⟩ := Rect.reduce m r
  let D := cross m * (R*C)
  let e := m+r+2
  let c := (5*C + restoreCost m b * D^e) + restoreCost m b*D
  refine ⟨c,by unfold c; omega,?_⟩
  intro n hn H V _ _ _ _ _ F hF
  have aux : ∀ {t d : ℕ}, 2 ≤ t → ∀ {U Z : Type}
      [AddCommGroup U] [Module ℚ U] [AddCommGroup Z] [Module ℚ Z]
      {T : Tab m r H U} {A : H → Prop} {M : H → U →ₗ[ℚ] V},
      B m r t T → Drop.Controls Z t d T A M → Rect.Output (R*t) d T A M := by
    intro t d ht U Z _ _ _ _ T A M
    exact rect ht
  obtain ⟨L,hL,he⟩ := pay_step hc hr hn hb hi hF (h hn F hF) aux
  have hj : cross m * (R*(C*n)) = D*n := by unfold D; rw [mul_assoc,mul_assoc]
  rw [hj] at hL he
  refine ⟨L,hL.trans ?_,he.mono ?_⟩
  · rw [show m+1+r+1 = m+r+2 by omega,mul_pow,← mul_assoc (restoreCost m b),← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem chain (m r : ℕ) : ∃ K : ℕ, 1 ≤ K ∧ Drop.Lower m r K := by
  induction he : m+r using Nat.strong_induction_on generalizing m r with
  | h s ih =>
    induction m generalizing r with
    | zero =>
      cases r with
      | zero => exact ⟨_,by omega,base ordinary_zero⟩
      | succ r =>
        obtain ⟨K,_,hk⟩ := ih r (by omega) r 0 (by omega)
        exact ⟨_,by omega,base (ordinary hk)⟩
    | succ m ihm =>
      obtain ⟨a,ha,h₁⟩ := ih (m+r) (by omega) m r rfl
      obtain ⟨b,hb,h₂⟩ := ihm (r+1) (by omega)
      exact grow ha hb h₁ h₂

#print axioms across
#print axioms pay_step
#print axioms chain
end Cyclic.Orders.Return
end
