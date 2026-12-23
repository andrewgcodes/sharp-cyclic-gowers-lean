import OrdersReturnNearFourStack
import OrdersCoefficientsAlphabet

/-! Equation (2) of the pair argument. The lift, tag, and popularity
exponents are chosen before the word length and the capacity bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}

open Denom.Exact (IBox)
variable {F : ZMod p → ZMod p → ℝ}

lemma fixed_lift (ht : TaggedLifts) (hp : StablePredict) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
      ∀ {p m : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      ∀ (G : ZMod p → Vec m), Regular (A*n) G →
        ∃ (r : ℕ) (Y : ZMod p → Vec r) (v : ZMod p → Vec m),
          Lifts (C*n) Y ∧ StableGrid (C*n) Y ∧ (Cube.values v).card ≤ 2^(C*n) ∧
          (∀ w : Formal (ZMod p), w.eval Y = 0 → w.eval id = 0) ∧
          ∀ w : Formal (ZMod p), w.Valid v → w.eval Y = 0 → w.eval G = 0 := by
  obtain ⟨B,hB,h⟩ := ht A ha
  obtain ⟨D,hd,hs⟩ := hp (2*B) (by omega)
  refine ⟨D+B,by omega,fun n hn => ?_⟩
  obtain ⟨R,hR⟩ := hs n hn
  refine ⟨R,?_⟩
  intro p m _ hx G hG
  obtain ⟨d,Z,U,v,hZ,hv,he⟩ := h _ hn G hG
  obtain ⟨Z',hz',hw⟩ := with_clock (by have := Nat.le_mul_of_pos_left n hB; omega) hZ
  rw [← mul_assoc] at hz'
  obtain ⟨s,Y,hY,hy,ho⟩ := hR hx _ hz'
  have proj (w : Formal (ZMod p)) (h0 : w.eval Y = 0) : w.eval Z' = 0 := by
    funext i
    simpa only [Formal.eval_apply,ho,Pi.zero_apply] using congrFun h0 (i.castAdd s)
  rw [add_mul]
  refine ⟨_,Y,v,lift_up hY (by omega),stable_up hy (by omega),hv.trans (power_mono (by omega)),
    fun w h0 => (hw w (proj w h0)).2,?_⟩
  intro w hvalid h0
  have hv0 := hvalid.eval_eq_zero v (fun _ _ => id)
  have h1 : G = (fun x => U (Z x)) + v := funext he
  rw [h1,Formal.eval_add_fun,hv0,add_zero]
  exact (Formal.eval_map w U.toAddMonoidHom Z).trans
    ((congrArg U (hw w (proj w h0)).1).trans (map_zero U))

lemma first_test [Fact (Nat.Prime p)] (P : Palette n F) (M : Private j F)
    (s : Fin m → ZMod p) (i : Fin m → Fin (2^n)) {Y : ZMod p → Vec r} {v : ZMod p → Vec m}
    (hv : (Cube.values v).card ≤ 2^l)
    (hclock : ∀ w : Formal (ZMod p), w.eval Y = 0 → w.eval id = 0)
    (hkill : ∀ w : Formal (ZMod p), w.Valid v → w.eval Y = 0 → w.eval (stack P s i) = 0)
    (U : Vec d)
    (hs : eps (1+m*n) ≤ pr (fun a =>
      Covered M (L+j+1) e U (fun z => s z-a) ∧ (fun z => P.key a (s z-a)) = i))
    (hn : 1+m*n ≤ C) (hc : l + m*j + m*n ≤ C) :
    Nonempty (FirstTest C L e d F Y) := by
  choose tag ht using fun a => choose_tag P M s a v hv hc
  refine ⟨⟨_,(eps_le hn).trans hs,tag,hclock,U,?_⟩⟩
  intro a ha w hw hlen hzero
  have htag := fun x y h => ht a x y (hw x y h)
  have hz := hkill w (fun x y h => (htag x y h).1) hzero
  apply ha.1
  intro z
  let b := s z-a
  have h₁ : w.eval (M.tag b) = 0 :=
    hw.eval_eq_zero _ (fun x y hh => ((ht _ x y hh).2 z).1)
  have h₂ : w.eval (discrepancy P a b) = 0 :=
    hw.eval_eq_zero _ (fun x y hh => ((ht _ x y hh).2 z).2)
  have h₃ : w.eval (F (s z) + P.P (i z)) = 0 := by
    simpa only [Formal.eval_apply,stack,Pi.zero_apply] using congrFun hz z
  have h₄ : F b = (fun x => M.U b (M.Z b x)) + M.tag b := funext (M.formula b)
  have hi : P.key a b = i z := congrFun ha.2 z
  have hab : a+b = s z := add_sub_cancel _ _
  rw [discrepancy,hab,hi,← sub_add_eq_sub_sub,Formal.eval_sub_fun,h₃,sub_zero,
    Formal.eval_add_fun,h₄,Formal.eval_add_fun,h₁,add_zero] at h₂
  rw [eq_neg_of_add_eq_zero_left h₂]
  exact Coefficients.ibox_neg (horizontal_box (M.lifts b) hlen (hclock w hzero) (M.U b))

def First (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, A ≤ C ∧ ∀ L : ℕ, 1 ≤ L → ∃ D : ℕ, 1 ≤ D ∧
    ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ, ∀ {p n j : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    n ≤ A*t^b → j ≤ A*t^b → ∀ {F : ZMod p → ZMod p → ℝ},
    Palette n F → Private j F → ∃ (r d : ℕ) (Y : ZMod p → Vec r),
      d ≤ D*t^(b+1) ∧ Lifts (C*t^b) Y ∧ StableGrid (C*t^b) Y ∧
        Nonempty (FirstTest (C*t^b) (L*t^b) (D*t^b) d F Y)

theorem first (hb : 1 ≤ b) (ht : TaggedLifts) (hp : StablePredict)
    (hc : RealCapacity b) : First b := by
  intro A ha
  let m := 1+8*b
  obtain ⟨K,_,hK⟩ := fixed_lift ht hp (m*(A+A)) (Nat.mul_pos (by unfold m; omega) (by omega))
  let C := A+1+K+m*A+m*A
  refine ⟨C,by unfold C; omega,?_⟩
  intro L hl
  obtain ⟨D,hD,h⟩ := first_capacity hc (L+A+1) (by omega)
  refine ⟨D,hD,fun t ht => ?_⟩
  have htt : 2 ≤ t^b := ht.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨R,hR⟩ := hK (t^b) htt
  refine ⟨R,?_⟩
  intro p n j _ hlarge hn hj F P M
  have hw : L*t^b + j + 1 ≤ (L+A+1)*t^b := by simp only [add_mul,one_mul]; omega
  obtain ⟨d,hd,U,hU⟩ := h t ht (by omega : j ≤ (L+A+1)*t^b) hw M
  obtain ⟨s,i,hs⟩ := freeze_partner _ hU P.key
  have hk : m*(n+n) ≤ m*(A+A)*t^b := by rw [mul_assoc m,add_mul A A]; exact Nat.mul_le_mul_left m (Nat.add_le_add hn hn)
  obtain ⟨r,Y,v,hY,hy,hv,hclock,hkill⟩ := hR hlarge _ (reg_mono (stack_regular P s i) hk)
  have eq : C*t^b = A*t^b+t^b+K*t^b+m*(A*t^b)+m*(A*t^b) := by unfold C; ring
  have h₁ := Nat.mul_le_mul_left m hn
  have h₂ := Nat.mul_le_mul_left m hj
  exact ⟨r,d,Y,hd,lift_up hY (by omega),stable_up hy (by omega),
    first_test P M s i hv hclock hkill U hs (by change 1+m*n ≤ _; omega)
      (by change _ + m*j + m*n ≤ _; omega)⟩

#print axioms first
end PairProof
end Cyclic.Orders.NearFour
end
