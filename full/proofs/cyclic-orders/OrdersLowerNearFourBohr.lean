import OrdersNetworkNearFourGreedy
import OrdersLowerNearFourTranslation

/-! The scaled Bohr sets form an additive family. Greedy masking at
entropy scale ε²/16 produces a law on the T-fold enlargement. Entropy
diminishes under convolution, so its difference law still passes all
two-point translation tests. -/
noncomputable section
namespace Cyclic.Orders.NearFour.MaskProof
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [Fintype G] [AddCommGroup G] {T : ℕ} {δ ε : ℝ}

def arc (D : Finset (Fourier.Char G)) (δ : ℝ) (j : ℕ) (w : G) :=
  ∀ x ∈ D, ‖x w - 1‖ ≤ (j:ℝ)*δ

lemma arc_add (D : Finset (Fourier.Char G)) (hδ : 0 ≤ δ) : Mask.Additive (arc D δ) := by
  refine ⟨?_,?_,?_⟩
  · intro j x _
    simpa only [AddChar.map_zero_eq_one,sub_self,norm_zero] using
      (mul_nonneg (Nat.cast_nonneg j) hδ)
  · intro r s hrs w hw x hx
    exact (hw x hx).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrs) hδ)
  intro r s u v hu hv x hx
  rw [AddChar.map_add_eq_mul,show x u * x v - 1 = (x u - 1)*x v + (x v-1) by ring,
    Nat.cast_add,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,AddChar.norm_apply,mul_one]
  exact add_le_add (hu x hx) (hv x hx)

lemma arc_dif (D : Finset (Fourier.Char G)) (hδ : 0 ≤ δ) {V : Law G}
    (hv : Supported V (arc D δ T)) :
    Supported (V.dif V) (arc D δ (T+T)) := by
  have hn : Supported V.opp (arc D δ T) := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := (V.map_support (-·) w).mp hw
    intro x hx
    rw [AddChar.map_neg_eq_conj,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj]
    exact hv u hu x hx
  exact Mask.support_conv hv hn fun _ _ => (arc_add D hδ).2.2

theorem bohr_law (D : Finset (Fourier.Char G)) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (ht : Real.log (Fintype.card G) < (T:ℝ) * (ε^2/16)) :
    ∃ V : Law G,
      (∀ r : ℕ, Supported (convPow (V.dif V) r) (arc D δ (r*(T+T)))) ∧
      ∀ w : G, (∀ x ∈ D, ‖x w - 1‖ ≤ δ) →
        (∑ z, |(V.dif V).mass (z+w) - (V.dif V).mass z|) ≤ ε := by
  have h := arc_add D hδ
  obtain ⟨V,hv,hcost⟩ := Mask.greedy (Law.pure 0) h 1 T
    (by positivity : 0 < ε^2/16) (fun X _ => X.H_card.trans_lt ht)
  rw [mul_one] at hv
  rw [zero_conv] at hcost
  refine ⟨V,Mask.power_support h (arc_dif D hδ hv),?_⟩
  intro w hw
  apply translation _ _ hε.le
  refine (Law.diminish V V.opp _).trans ((Mask.le_cap _ ?_).trans hcost)
  intro z hz
  obtain ⟨i,_,rfl⟩ := ((Law.unif Bool).map_support (fun b => if b then w else 0) z).mp hz
  cases i
  · exact h.1 _
  · intro x hx
    simpa only [if_true,Nat.cast_one,one_mul] using hw x hx

#print axioms bohr_law
end Cyclic.Orders.NearFour.MaskProof
end
