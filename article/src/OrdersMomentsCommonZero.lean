import OrdersMomentsRates
import OrdersMomentsCommonDefs
import OrdersDescentNP
import OrdersShortAgreementN

/-! Explicit weighted-circle recovery for the fixed box base. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Moments
variable {k d L a b : ℕ} {H : Type} [AddCommGroup H]

lemma scalar_integral {v : H → Fin d → ℝ}
    (he : ∀ c : Params k H, ∃ z : Row d, diff univ v c = castRow z)
    (j : Fin d) (c : Params k H) : ∃ z : ℤ, alt (fun t => v (slot t c) j) = (z:ℝ) := by
  obtain ⟨z,hz⟩ := he c
  exact ⟨z j,by rw [← signed_full,← signed_apply univ (fun t => v (slot t c)) j]; exact congrFun hz j⟩

theorem common_zero (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H] {L d : ℕ},
      2 ≤ L → d ≤ L → ∀ (u : Fin d → ℝ) (f : H → ℝ) {η : ℝ}, 0 ≤ η →
      pr (fun c : Params k H => ¬(box u).holds (2^L) (alt (fun t => f (slot t c)))) ≤ η →
      ∃ g, NP (k-1) (L^C) g ∧ pr (fun x => f x ≠ g x) ≤ C*η := by
  obtain ⟨C,hC,hr,hb⟩ := (MSize.linear.mul (MSize.bits_poly 0 k)).raise
    (max (1/radius k) (2*(1+repairCost k*3)))
  refine ⟨C,hC,?_⟩
  intro H _ _ L d hL hd u f η hη h
  by_cases hs : η ≤ radius k
  · have hh : pr (fun c : Params k H => ¬(box u).holds (2^L) (diff univ f c)) ≤ η := by
      simpa only [diff,signed_full] using h
    obtain ⟨D,v,a,_,_,hv,he,ha⟩ := Moments.base hη hs hh
    refine ⟨fun x => a + (∑ j, v x j * u j) / D,?_,ha.trans ?_⟩
    · let M := MSize.bits 0 k L
      have hl : 1 ≤ M := by unfold M MSize.bits; omega
      have hp (j : Fin d) : NP (k-1) M (fun x => v x j) := by
        apply NP.circle (by omega) hl (fun x => (hv x j).trans (MSize.lift_bound _ _ hd))
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
        exact scalar_integral he j
      have hsum := NP.sum (F := fun j x => u j * v x j) (fun j => (hp j).scale (u j))
      have hm := (NP.const H (k-1) 0 a).add (hsum.scale ((D:ℝ)⁻¹))
      rw [Fintype.card_fin,zero_add] at hm
      have hdim := (Nat.mul_le_mul_right M hd).trans (hb L hL)
      simpa only [div_eq_inv_mul,mul_comm (u _)] using hm.mono hdim
    · unfold loss
      have ht := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hr) hη
      linarith
  · have ht : 1 ≤ (C:ℝ)*η :=
      ((div_le_iff₀ (radius_pos k)).mp ((le_max_left _ _).trans hr)).trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge hs) (Nat.cast_nonneg _))
    exact ⟨_,NP.const H (k-1) (L^C) 0,(pr_range _).2.trans ht⟩

lemma N.constant_box {F : Finset (H → ℝ)} {S : Finset H} {z : ℝ}
    (hz : N 0 L F S z) :
    (box (fun j : Fin F.card => (F.equivFin.symm j).1 0)).holds (2^L) z := by
  have he : ∀ y ∈ generators 0 F S, ∃ i : Fin F.card, (F.equivFin.symm i).1 0 = y := by
    intro y hy
    obtain ⟨⟨f,x⟩,hh,rfl⟩ := mem_image.mp hy
    obtain ⟨hf,hx⟩ := mem_product.mp hh
    have h₀ : x = 0 := mem_singleton.mp hx
    exact ⟨F.equivFin ⟨f,hf⟩,by simp [h₀]⟩
  obtain ⟨w,hw,hv⟩ := Span.destr hz _ he
  exact ⟨w,fun i => by exact_mod_cast (show ((w i).natAbs : ℤ) ≤ (↑(2^L : ℕ) : ℤ) by
    simpa using hw i), hv⟩

lemma zero_args {F : Finset (H → ℝ)} {S : Finset H} {z : ℝ} (U : Finset H)
    (hz : N 0 L F S z) : N 0 L F U z := by
  unfold N generators at hz ⊢
  simpa only [forms] using hz

variable [Fintype H]

lemma common_edge {F : Finset (H → ℝ)} (g : H → ℝ) :
    ∃ a, pr (fun x => ¬N 0 L F {x} (g x-a)) ≤
      pr (fun c : Params 1 H => ¬Agreement.Good 0 L F g c) := by
  let φ := fun c : Params 1 H => (c.2 + c.1 0,c.2)
  have ha (c d) : φ (c+d) = φ c + φ d :=
    Prod.ext (by simp only [φ,Prod.snd_add,Prod.fst_add,Pi.add_apply]; abel) rfl
  have hs : Function.Surjective φ := fun z => ⟨(fun _ => z.1-z.2,z.2),by simp [φ]⟩
  let P := fun y x => ¬N 0 L F {x} (g x-g y)
  obtain ⟨y,hy⟩ := choose_slice P
  refine ⟨g y,hy.trans ?_⟩
  rw [← pr_hom φ ha hs]
  apply pr_mono
  intro c hc he
  apply hc
  unfold Agreement.Good at he
  rw [← signed_full] at he
  change N 0 L F _ (diff univ g c) at he
  rw [show (univ : Word 1) = {0} by ext i; simp [Subsingleton.elim i 0],diff_singleton] at he
  exact zero_args _ he

#print axioms common_zero
#print axioms common_edge
end Cyclic.Orders.Agreement
end
