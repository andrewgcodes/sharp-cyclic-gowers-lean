import OrdersControlMultiQuant
import OrdersControlMultiRead
import OrdersControlMultiCorrect

/-! Descent along a fixed section. The complexity exponent depends only
on the step and the number of domain coordinates. Neither the height of
the input readout nor the two moduli enter the estimates. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}

open Period.Quant
variable {V : ℝ}

lemma correction_bound (hG : G.ChartBound V) {x y z : Vec d} (hx : ‖x‖ ≤ V)
    (hy : ‖y‖ ≤ V) (hz : ‖z‖ ≤ V) :
    ‖G.mul (G.inv (G.mul x y)) z‖ ≤ V^((G.step+2)^3) := by
  let s := G.step+2
  have hv := hG.one
  have hp := zero_le_one.trans hv
  have h₁ : ‖G.mul x y‖ ≤ V^s := by
    simpa only [s,pow_succ' V (G.step+1)] using hG.mul_bound V hv _ _ hx hy
  have hl : V ≤ V^s := le_self_pow₀ hv (by unfold s; omega)
  have h₂ : ‖G.inv (G.mul x y)‖ ≤ (V^s)^s := by
    have h := hG.inv_bound _ (hv.trans hl) _ h₁
    rw [show s = G.step+2 from rfl,pow_succ' (V^(G.step+2)) (G.step+1)]
    exact h.trans (mul_le_mul_of_nonneg_right hl (pow_nonneg (pow_nonneg hp _) _))
  have hl' := hl.trans (le_self_pow₀ (hv.trans hl) (show s ≠ 0 by unfold s; omega))
  have h := hG.mul_bound _ (hv.trans hl') _ _ h₂ (hz.trans hl')
  have he : (G.step+2)^3 = s*s*s := by unfold s;ring
  rw [he,pow_mul,pow_mul]
  rw [show s = G.step+2 from rfl,pow_succ' ((V^(G.step+2))^(G.step+2)) (G.step+1)]
  exact h.trans (mul_le_mul_of_nonneg_right hl' (by positivity))

theorem positive_descend (k b : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {M N L : ℕ} [NeZero N], 2 ≤ L → ∀ (v : Fin b → ZMod M)
      {f : (Fin b → ZMod M) → ℝ}, NP k L f → NP k (L^c) (fun x => f (sectionAt N v x)) := by
  obtain ⟨p,hp,h⟩ := tower_bound k b hk
  obtain ⟨a,_,ha⟩ := seed 0 (size b k)
  let s := (k+2)^3
  let c := p+a
  have hs : 1 ≤ s := by unfold s; exact Nat.succ_le_of_lt (by positivity)
  have hc : 1 ≤ c := by unfold c; omega
  refine ⟨c+s,by omega,?_⟩
  intro M N L _ hL v f hf
  obtain ⟨d,hd,G,hG,hC,g,hg,hg',F,hF,hf⟩ := hf
  obtain ⟨m,hm,T,hT,hT',U,hU⟩ := h hL hd G hG hC
  obtain ⟨y,q,hy,hb,hq,hq',he⟩ := U.section_read N v hg
  have hp' : p ≤ c := Nat.le_add_right _ _
  have ht := cap_mono hL hp'
  have hl : (2:ℝ)^L ≤ cap L c := bits_le_cap hL hc
  have hol : 1 ≤ cap L c := one_le_two.trans (cap_two hL _)
  have hl' : cap L c ≤ cap L (c+s) := cap_mono hL (Nat.le_add_right _ _)
  have hmd : m+d ≤ L^(c+s) := calc
    m+d ≤ L^c+L^c := Nat.add_le_add (hm.trans (Nat.pow_le_pow_right (by omega) hp'))
      (hd.trans (Nat.le_self_pow (by omega) _))
    _ = L^c*2 := (Nat.mul_two _).symm
    _ ≤ L^c*L := Nat.mul_le_mul_left _ hL
    _ = L^(c+1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hc' (x) : ‖G.mul (G.inv (U.read q (y x))) (g (sectionAt N v x))‖ ≤ cap L (c+s) := by
    have hx := hq' x
    rw [hG] at hx
    have hu := correction_bound (hC.mono hl)
      (hx.trans ((ha L hL).2.trans (cap_mono hL (Nat.le_add_left _ _))))
      ((hU (y x) (hb x)).trans ht) ((hg' (sectionAt N v x)).trans hl)
    rw [hG] at hu
    exact hu.trans (absorb_pow hL c _)
  simp only [hf]
  rw [← hG] at hF ⊢
  exact correct hmd (hT.trans hG.symm) (hT'.mono (ht.trans hl')) (hC.mono (hl.trans hl'))
    hy (fun x => (hb x).trans (hol.trans hl')) (U.read_form hq) he hc' hF

end Cyclic.Orders.Agreement.Multi

namespace Cyclic.Orders.Agreement.NP
open Nil
set_option autoImplicit false

theorem descend (e b : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {M N L : ℕ} [NeZero N], 2 ≤ L →
      ∀ (v : Fin b → ZMod M) {f : (Fin b → ZMod M) → ℝ}, NP e L f →
        NP e (L^c) (fun x : Fin b → ZMod N => f (fun i => (↑(x i).val : ZMod M) + v i)) := by
  by_cases h : 1 ≤ e
  · exact Multi.positive_descend e b h
  refine ⟨1,le_rfl,?_⟩
  intro M N L _ _ v f hf
  obtain ⟨d,_,G,hG,_,g,_,_,F,_,hf⟩ := hf
  have hg (x) : g x = 0 := funext fun i => by
    have := G.positive i
    have := G.degree i
    omega
  simp only [hf,hg]
  exact const _ _ _ _

#print axioms descend
end Cyclic.Orders.Agreement.NP
end
