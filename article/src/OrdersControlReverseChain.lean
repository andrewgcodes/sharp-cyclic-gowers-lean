import OrdersControlReverseStart

/-! Iterate the lowering operation without conditioning the cube law
or changing the variable term. Each stage costs one dyadic bit of
event density, and its bit budget is fixed before the prime. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j h a b L n d : ℕ}

def ReverseStep (k h j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → ∀ {n : ℕ}, 2 ≤ n → n ≤ L →
      ∀ {T : Domain p a b → Domain p a b → ℝ} {E : Params k (Domain p a b) → Prop},
        Choice j L T → eps n ≤ Cube.pr E → ReverseStage k h L T E →
          ∃ E', (∀ c, E' c → E c) ∧ eps (n+1) ≤ Cube.pr E' ∧
            ReverseStage k (h-1) (L^C) T E'

def ReverseRun (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → 2 ≤ n → n ≤ L → ∀ {f : Domain p a b → ℝ} {T : Domain p a b → Domain p a b → ℝ}
      {E : Params k (Domain p a b) → Prop}, NP (k-1) L f → Choice j L T → eps n ≤ Cube.pr E →
      (∀ c, E c → alt (fun w => f (slot w c) + T (slot w c) (slot w c)) = 0) →
      ∃ E', (∀ c, E' c → E c) ∧ eps (C*n) ≤ Cube.pr E' ∧ ReverseStage k j (L^C) T E'

theorem reverse_chain (k j a b r : ℕ)
    (step : ∀ h, j < h → h ≤ j+r → ReverseStep k h j a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → 2 ≤ n → n ≤ L →
        ∀ {T : Domain p a b → Domain p a b → ℝ} {E : Params k (Domain p a b) → Prop},
          Choice j L T → eps n ≤ Cube.pr E → ReverseStage k (j+r) L T E →
            ∃ E', (∀ c, E' c → E c) ∧ eps (n+r) ≤ Cube.pr E' ∧ ReverseStage k j (L^C) T E' := by
  induction r with
  | zero =>
    refine ⟨1,le_rfl,fun L _ => ⟨0,?_⟩⟩
    intro n p _ _ _ _ T E _ he hs
    exact ⟨E,fun _ h => h,he,by simpa using hs⟩
  | succ r ih =>
    obtain ⟨c,hc,h⟩ := step (j+r.succ) (by omega) le_rfl
    obtain ⟨d,hd,g⟩ := ih (fun i hi hi' => step i hi (by omega))
    refine ⟨(c+1)*d,Nat.mul_pos (by omega) hd,?_⟩
    intro L hL
    have hb : L ≤ L^c := Nat.le_self_pow (by omega) _
    have hm : L+1 ≤ L^(c+1) := by rw [pow_succ]; nlinarith
    obtain ⟨P,hP⟩ := h L hL
    obtain ⟨Q,hQ⟩ := g (L^(c+1)) (by omega)
    refine ⟨max P Q,?_⟩
    intro n p _ hp hn hnL T E ht he hs
    obtain ⟨Y,hy,hdens,hs'⟩ := hP ((le_max_left _ _).trans hp) hn hnL ht he hs
    rw [show j+r.succ-1 = j+r by omega] at hs'
    obtain ⟨Z,hz,hden,hout⟩ := hQ ((le_max_right _ _).trans hp)
      (n := n+1) (by omega) (by omega) (ht.mono (by omega)) hdens
      (hs'.mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
    rw [pow_mul L,show n+r.succ = n+1+r by omega]
    exact ⟨Z,fun x hx => hy x (hz x hx),hden,hout⟩

theorem reverse_stage_of (k j a b : ℕ) (hj : j+2 ≤ k)
    (step : ∀ h, j < h → h+2 ≤ k → ReverseStep k h j a b) : ReverseRun k j a b := by
  obtain ⟨c,hc,h⟩ := reverse_start k (by omega)
  obtain ⟨d,hd,g⟩ := reverse_chain k j a b (k-2-j) (fun i hi hi' => step i hi (by omega))
  refine ⟨c*d+k,Nat.le_trans (Nat.mul_pos hc hd) (Nat.le_add_right _ _),?_⟩
  intro L hL
  have hl : L ≤ L^c := Nat.le_self_pow (by omega) _
  obtain ⟨P,hP⟩ := g (L^c) (hL.trans hl)
  refine ⟨P,?_⟩
  intro n p _ hp hn hnL f T E hf ht he halt
  have hs := h hL hf halt
  rw [show j+(k-2-j) = k-2 by omega] at hP
  obtain ⟨Y,hy,hdens,hout⟩ := hP hp hn (hnL.trans hl) (ht.mono hl) he hs
  have hbits : (L^c)^d ≤ L^(c*d+k) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have hcost : n+(k-2-j) ≤ (c*d+k)*n := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.mul_pos hc hd))
      (le_trans (by omega : k-2-j ≤ k) (Nat.le_mul_of_pos_right _ (by omega)))
  exact ⟨Y,hy,(eps_le hcost).trans hdens,hout.mono hbits⟩

#print axioms reverse_chain
#print axioms reverse_stage_of
end Cyclic.Orders.Agreement
end
