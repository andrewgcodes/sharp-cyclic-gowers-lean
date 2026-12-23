import OrdersCoordCarry

/-! One common list for all integral perturbations of all binomial
monomials. The list size does not depend on the perturbations. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Nil Nil.Bin Finset
open scoped Classical
set_option autoImplicit false

namespace Carry
theorem list_cost (e : ℕ) : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {H : Type} [AddCommGroup H] {L d : ℕ}, 2 ≤ L → d ≤ L →
    ∀ (G : Model d), G.step = e → G.ChartBound ((2:ℝ)^L) →
    ∀ (g : H → Vec d), G.Polynomial g → (∀ x, ‖g x‖ ≤ (2:ℝ)^L) →
      Fintype.card (Index G) ≤ L^C ∧ (Fintype.card (Index G))^2 ≤ L^C ∧
      (∀ a t, NP (e-1) (L^C) (fun x => t * lower G a (g x))) ∧
      ∀ (b : Index G) (x γ : Vec d), integral γ → ‖γ‖ ≤ (2:ℝ)^L →
      ∀ (s : ℤ), |s| ≤ 1 → (grade G b = G.step → s = 1) →
        ∃ z : Index G → ℤ, (∀ a, |z a| ≤ (2:ℤ)^(L^C)) ∧
          mon b.val (G.mul x γ) - (s:ℝ) * mon b.val x =
          ∑ a, (z a:ℝ) * lower G a x := by
  obtain ⟨u,hu,hform⟩ := NP.of_form (e-1)
  let C := max u (max (2*e*2) (4*rawExp e+2))
  refine ⟨C,hu.trans (le_max_left _ _),?_⟩
  intro H inst L d hL hd G hs hc g hg hb
  have hp : 0 < L := by omega
  have hsize := size hd hL G
  refine ⟨hsize.trans (Nat.pow_le_pow_right hp (by unfold C; omega)),?_,?_,?_⟩
  · refine (Nat.pow_le_pow_left hsize 2).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp (by unfold C; omega)
  · intro a t
    have h := (lower_form G a).scale t
    rw [hs] at h
    exact (hform hL hd hc hg hb h).mono (Nat.pow_le_pow_right hp (le_max_left _ _))
  intro b x γ hi hγ s hs' ht
  obtain ⟨z,hz,h⟩ := coefficients hd hL hc b x γ hi hγ s hs' ht
  refine ⟨z,fun a => (hz a).trans ?_,h⟩
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right hp (by rw [hs]; unfold C; omega))

end Carry

theorem lower_list (e : ℕ) (_he : 1 ≤ e) : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {H : Type} [AddCommGroup H] {L d : ℕ}, 2 ≤ L → d ≤ L →
    ∀ (G : Model d), G.step = e → G.ChartBound ((2:ℝ)^L) →
    ∀ (g : H → Vec d), G.Polynomial g → (∀ x, ‖g x‖ ≤ (2:ℝ)^L) →
    ∀ M : ℕ, L ≤ M → ∃ r ≤ M^C, ∃ F : Fin r → H → ℝ,
      (∀ i, NP (e-1) (M^C) (F i)) ∧
      ∀ (Q : Bin.Index G) (x : H) (γ : Vec d), integral γ → ‖γ‖ ≤ (2:ℝ)^M →
        ∃ z : Fin r → ℤ, (∀ i, |z i| ≤ (2:ℤ)^(M^C)) ∧
          Bin.mon Q.val (G.mul (g x) γ) -
            (if Bin.grade G Q = e then Bin.mon Q.val (g x) else 0) =
          ∑ i, (z i : ℝ) * F i x := by
  obtain ⟨C,hC,h⟩ := Carry.list_cost e
  refine ⟨C,hC,?_⟩
  intro H inst L d hL hd G hs hc g hg hb M hM
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hM
  obtain ⟨hr,_,hF,hz⟩ := h (hL.trans hM) (hd.trans hM) G hs (hc.mono hpow) g hg
    (fun x => (hb x).trans hpow)
  let E := (Fintype.equivFin (Index G)).symm
  refine ⟨_,hr,fun i x => Carry.lower G (E i) (g x),fun i => ?_,?_⟩
  · simpa only [one_mul] using hF (E i) 1
  intro Q x γ hi hγ
  let s : ℤ := if grade G Q = e then 1 else 0
  obtain ⟨z,hb',he⟩ := hz Q (g x) γ hi hγ s (by unfold s; split <;> simp)
    (fun h => if_pos (h.trans hs))
  refine ⟨fun i => z (E i),fun i => hb' _,?_⟩
  have ht : (s:ℝ) * mon Q.val (g x) =
      if grade G Q = e then mon Q.val (g x) else 0 := by
    by_cases hh : grade G Q = e <;> simp [s,hh]
  rw [ht] at he
  exact he.trans (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm

#print axioms Carry.list_cost
#print axioms lower_list
end Cyclic.Orders.Agreement
