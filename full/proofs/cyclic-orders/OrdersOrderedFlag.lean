import OrdersOrderedFlagLaw
import OrdersOrderedFlagCorrections
import OrdersOrderedFlagAdapter

/-! A single shift law serves the fourth moment and the prediction
of corrected digits at every corner of every cube. The predictor
alphabet may be large, while its variation and hit probability depend
only on the joint defect budget and the fixed cube dimension. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m k n r b a c : ℕ}

open scoped Pointwise

namespace Digit
variable [NeZero p] {u : ZMod p → Sharp.Z m}
  {R : Finset (Sharp.Z m)} {E : Finset (ZMod p)} {w : ZMod p → ℝ}

def shifts (u : ZMod p → Sharp.Z m) (R : Finset (Sharp.Z m)) :=
  R.image (fun v => v+u 0)

theorem shift_mass (hw : ∀ t, 0 ≤ w t)
    (hu : ∀ x y, x-y ∈ E-E → u x - u y ∈ R)
    (h : eps n ≤ 𝔼 x, if x ∈ E-E then w x else 0) :
    eps n ≤ 𝔼 x, if u x ∈ shifts u R then w x else 0 := by
  apply h.trans
  apply expect_le_expect
  intro x _
  by_cases hx : x ∈ E-E
  · have he : u x ∈ shifts u R :=
      mem_image.mpr ⟨_,hu x 0 (by simpa using hx),sub_add_cancel _ _⟩
    simp [he,hx]
  · simp only [hx,if_false]
    split
    · exact hw _
    · exact le_rfl

def cost (r a : ℕ) := 2*a + 5*r + 8

theorem build (hn : 2 ≤ n) {Z : ZMod p → Vec m} {U : Fin m → ZMod p}
    {T : Finset (Sharp.Z m)}
    (hZ : Lifts n Z) (hT : T.card ≤ 2^n) (hB : ∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^n)
    (hu : ∀ x i, (u x i:ℝ) = Z x i - CenterGuard.tuple U x i)
    (hreg : Regular (4*n) u)
    {γ : Fin k → ZMod p} (hk : k ≤ a*n) (hw : Kernel γ b (a*n) w)
    (hr : R.Nonempty) (hsize : R.card ≤ 2^(a*n))
    (huse : ∀ x y, x-y ∈ E-E → u x - u y ∈ R)
    (hgood : eps (a*n) ≤ 𝔼 x, if x ∈ E-E then w x else 0) (r : ℕ) :
    ∃ (V : Finset (Sharp.Z m)) (ρ : ZMod p → Sharp.Z m → ℝ),
      Predictor (cost r a*n) u γ V ρ w (shifts u R) ∧
      ∀ (h : X p r) (x : ZMod p) (y : Fin r → Vec m),
        (∀ i, ∃ v ∈ T, ∀ j, y i j = Z (h i) j + (v j:ℝ)) →
        ∀ (ω : Word r) (v : Sharp.Z m),
        (∀ j, CenterGuard.tuple U (Gowers.vertex h x ω) j + (v j:ℝ) = Z x j + ∑ i ∈ ω, y i j) →
        v ∈ V ∧ eps (cost r a*n) ≤ ρ (Gowers.vertex h x ω) v := by
  let V := alphabet m ((2*r+3)*n)
  let D := r • stepList Z T
  let ρ := U3.Predict.decideAt w (D+R) V 0 u
  have hV : (0 : Sharp.Z m) ∈ V := alphabet_mem.mpr (by simp)
  have hD : (0 : Sharp.Z m) ∈ D := by
    simpa only [smul_zero] using nsmul_mem_nsmul (n := r)
      (show (0 : Sharp.Z m) ∈ stepList Z T from mem_insert_self _ _)
  have hR : (D+R).Nonempty := Finset.Nonempty.add ⟨_,hD⟩ hr
  have hd : (D+R).card ≤ 2^((3*r)*n+a*n) := by
    rw [pow_add]
    exact Finset.card_add_le.trans (Nat.mul_le_mul (corrections_card hn hZ hT) hsize)
  have hl : cost r a*n = 2*(a*n) + 5*(r*n) + 8*n := by unfold cost;ring
  have ha : a*n ≤ cost r a*n := by omega
  have hp (x) := (hw.pos x).le
  refine ⟨V,ρ,⟨hk.trans ha,?_,U3.Predict.decision_nn hp _ _ _ _,
    U3.Predict.decision_total hw.mean hR hV _,supported hV (D+R) w u,
    ?_,?_,hp,hw.mean,(hw.enlarge ha).support,?_,?_⟩,?_⟩
  · intro v hv i
    exact (alphabet_mem.mp hv i).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by unfold cost;omega)))
  · intro x y δ hδ hb
    exact (variation hw hR hV u x y δ hδ hb).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) hδ)
  · exact Nat.le_trans hreg (Nat.pow_le_pow_right (by decide) (by omega))
  · exact card_image_le.trans (hsize.trans (Nat.pow_le_pow_right (by decide) ha))
  · exact (eps_le ha).trans (shift_mass hp huse hgood)
  intro h x y hy ω v hv
  have hv' : v ∈ V := correct_bound hn hZ hB hy hv
  have he := carries hZ hu hy hv
  refine ⟨hv',(eps_le ?_).trans (hit_mass hp u huse hgood hd hv' he)⟩
  rw [mul_assoc 3 r]
  omega

end Digit

theorem digit_predict (r : ℕ) : DigitPredict r := by
  obtain ⟨a,_,h⟩ := Digit.shared
  refine ⟨Digit.cost r a,by unfold Digit.cost;omega,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := h n hn
  refine ⟨P,?_⟩
  intro p _ hp m Z U T hZ hU hT hB
  choose u hu using hU
  have h₁ (x i) : (u x i:ℝ) = Z x i - CenterGuard.tuple U x i := (hu x i).symm
  have hreg := Digit.digit_regular hZ h₁
  obtain ⟨k,γ,w,R,E,b,hk,hw,hr,hsize,huse,hgood⟩ :=
    hP hp u hreg (Digit.digit_alphabet hn hZ h₁)
  obtain ⟨V,ρ,hρ,hit⟩ := Digit.build hn hZ hT hB h₁ hreg hk hw hr hsize huse hgood r
  exact ⟨u,k,γ,V,ρ,w,_,hρ,h₁,hit⟩

#check digit_predict
#print axioms digit_predict
end Cyclic.Orders.Flag
end
