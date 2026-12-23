import OrdersApexCarryRows
import OrdersApexCarryCover
import OrdersCoordLowerList

/-! Single binomial monomial. A lower-weight term uses the same base
list with zero translation and the zero primitive. For a top term
only integer weights multiply the translation errors. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Carry
open Nil Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k e L c C d : ℕ}

lemma monomial_cost (hL : 2 ≤ L) (hC : 1 ≤ C) (hc : 1 ≤ c) (e : ℕ) :
    let M := L^C
    let B := L^(2*e+1+C*c)
    L ≤ M ∧ M + M^c ≤ B ∧ (L^(2*e)+1) * M^c ≤ B := by
  dsimp only
  have hp : 0 < L := by omega
  have hcc := Nat.le_mul_of_pos_right C hc
  have hM := Nat.pow_le_pow_right hp hcc
  have hs : L^(2*e) + 1 ≤ L^(2*e+1) := by
    rw [pow_succ]
    have hx := Nat.mul_le_mul_left (L^(2*e)) hL
    have hy := Nat.one_le_pow (2*e) L hp
    omega
  rw [← pow_mul]
  refine ⟨Nat.le_self_pow (by omega) _,?_,?_⟩
  · have hx := Nat.mul_le_mul_right (L^(C*c)) hL
    refine le_trans (by omega : L^C+L^(C*c) ≤ L*L^(C*c)) ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by omega)
  rw [pow_add]
  exact Nat.mul_le_mul_right _ hs

theorem monomials (he : 1 ≤ e) (hek : e+1 < k) (ho : BasedOrbit k e) :
    ∃ A : ℕ, 1 ≤ A ∧ 2*e ≤ A ∧ ∀ {p a b : ℕ} [Fact (Nat.Prime p)], k < p →
      ∀ {ρ : Domain p (a*(k-1)) b →+ Domain p a b}, Compatible (k := k) ρ →
      ∀ {d L : ℕ}, 2 ≤ L → d ≤ L → ∀ (G : Model d), G.step = e → G.ChartBound ((2:ℝ)^L) →
      ∀ (r : Domain p a b → Vec d), G.Polynomial r → r 0 = 0 → (∀ x, ‖r x‖ ≤ (2:ℝ)^L) →
      ∀ (v : Domain p a b → ℝ), IntegralLift (k-e) L v →
      ∀ Q : Bin.Index G, Single ρ k e L (L^A) (fun x => Bin.mon Q.val (r x)) v := by
  obtain ⟨C,hC,H⟩ := ho
  obtain ⟨c,hc,hlist⟩ := lower_list e he
  let A := 2*e+1+C*c
  refine ⟨A,by unfold A;omega,by unfold A;omega,?_⟩
  intro p a b _ hp ρ hρ d L hL hd G hs hchart r hr hr₀ hb v hv Q
  let M := L^C
  let B := L^A
  obtain ⟨hM,hadd,hprod⟩ := monomial_cost hL hC hc e
  change L ≤ M at hM
  change M+M^c ≤ B at hadd
  change (L^(2*e)+1)*M^c ≤ B at hprod
  have ht : M^c ≤ B := by omega
  obtain ⟨R,hR,F,hF,hl⟩ := hlist hL hd G hs hchart r hr hb M hM
  by_cases hQ : Bin.grade G Q = e
  · obtain ⟨Z,hZ⟩ := H hp hρ hL hd G hs hchart r hr hr₀ hb v hv Q hQ
    have hcard : Fintype.card (Option (Bin.Index G) × Fin R) ≤ B := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
      have h := size hd hL G
      rw [hs] at h
      exact (Nat.mul_le_mul (Nat.add_le_add_right h 1) hR).trans hprod
    refine build (hZ.1.mono (by omega : M ≤ B)) hcard (fun j => F j.2)
      (fun j => (hF _).mono ht) ?_
    intro x q hx w hw
    apply witness_rows (L := M^c) (hQ.trans hs.symm) (by omega) (by omega) hZ F _ hadd x q hx w
    · exact fun t => (hw.1 t).trans (pow_le_pow_right₀ (by norm_num) hM)
    · rw [hs]; exact hw.2
    intro i y γ hi hγ
    unfold residual
    simpa only [hs] using! hl i y γ hi hγ
  refine ⟨_,NP.const _ _ B 0,R,hR.trans ht,F,fun i => (hF i).mono ht,?_⟩
  intro x q hx w hw
  have hrow (t : Word k) := hl Q (slot t q) 0 integral_zero (by simp)
  simp only [G.mul_zero,if_neg hQ,sub_zero] at hrow
  choose z hz heq using hrow
  refine ⟨fun t i => w t * z t i,?_,?_⟩
  · intro t i
    rw [abs_mul]
    refine (mul_le_mul (hw.1 t) (hz t i) (abs_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ((Nat.add_le_add_right hM _).trans hadd)
  simp only [weighted,heq,mul_sum,Int.cast_mul,mul_assoc,alt,smul_zero,sum_const_zero,sub_zero]

#print axioms monomial_cost
#print axioms monomials
end Cyclic.Orders.Agreement.Carry
end
