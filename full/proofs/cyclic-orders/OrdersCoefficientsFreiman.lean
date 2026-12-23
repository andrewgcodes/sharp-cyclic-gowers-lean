import OrdersCoefficientsGridDegree
import OrdersCoefficientsGridMass
import OrdersReturnProduct

/-! A common integral box on a dense partial separately Freiman
table. The factors may be different finite abelian groups. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact
open Return.Product (Freiman)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k : ℕ} {V : Type} [AddCommGroup V] {G : Fin s → Type}
  [∀ i, AddCommGroup (G i)] {P : (∀ i, G i) → Prop} {f : (∀ i, G i) → V}

namespace Grid

lemma slot_eq (a : Params k (Product G)) (w : Word k) :
    slot w a = grid a (fun _ => w) := by
  funext i
  simp only [slot,Gowers.vertex,grid,Pi.add_apply,Finset.sum_apply]

lemma affine_of_freiman (hf : Freiman P f) (a : Params k (Product G))
    (ha : ∀ w, P (grid a w)) : affine (fun w => f (grid a w)) := by
  intro b i w j hj
  apply hf i _ _ _ _ (ha _) (ha _) (ha _) (ha _)
  · intro l hl
    simp only [grid,Function.update_of_ne hl,and_self]
  · simp only [grid,Function.update_self,sum_insert hj,sum_empty,sum_singleton]
    abel

lemma exact_of_grid (hf : Freiman P f) (a : Params (s+1) (Product G))
    (ha : ∀ w, P (grid a w)) : exactCube P f a := by
  refine ⟨fun w => (slot_eq a w).symm ▸ ha _,?_⟩
  simp only [slot_eq]
  exact Completion.low_self.mp (diagonal (affine_of_freiman hf a ha))

end Grid

variable [∀ i, Fintype (G i)]

theorem freiman_cubes (hf : Freiman P f) :
    (pr P)^(2^((s+1)*s)) ≤ pr (exactCube (d := s+1) P f) :=
  (Grid.mass (k := s+1) P).trans (Cube.pr_mono (Grid.exact_of_grid hf))

theorem freiman_height (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n L : ℕ}, 2 ≤ n → n ≤ L →
      ∀ {G : Fin s → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
        {V : Type} [AddCommGroup V] [Module ℚ V] (A : (∀ i, G i) → Prop) (q : (∀ i, G i) → V),
      symbols A q ≤ 2^L → eps n ≤ pr A → Freiman A q →
      ∃ (S : (∀ i, G i) → Prop) (r N : ℕ) (u : Fin r → (∀ i, G i)),
        (∀ x, S x → A x) ∧ eps (C*n) ≤ pr S ∧ r ≤ L^C ∧ 0 < N ∧ N ≤ 2^(L^C) ∧
        (∀ i, A (u i)) ∧ ∀ x, S x → ∃ z : Fin r → ℤ, (∀ i, (z i).natAbs ≤ 2^(L^C)) ∧
          q x = ∑ i, z i • ((N:ℚ)⁻¹ • q (u i)) := by
  obtain ⟨a,ha,h⟩ := exact_height (s+1)
  let b := 2^((s+1)*s)
  have hb : 1 ≤ b := Nat.one_le_two_pow
  have hg : Growth (fun L => (b*L)^a) := ((Growth.const b).mul Growth.base).pow a
  obtain ⟨c,hc⟩ := hg
  let C := a*b+c
  refine ⟨C,(Nat.mul_pos ha hb).trans_le (Nat.le_add_right _ _),?_⟩
  intro n L hn hl G _ _ V _ _ A q hsy hpr hf
  have hh : eps (b*n) ≤ pr (exactCube (d := s+1) A q) := by
    rw [Nat.mul_comm b,eps_pow]
    exact (pow_le_pow_left₀ (eps_pos _).le hpr b).trans (freiman_cubes hf)
  have hL : (b*L)^a ≤ L^C := (hc L (hn.trans hl)).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
  have hs := hsy.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left L hb))
  obtain ⟨S,r,N,u,hS,hp,hr,hN,hb',hu,hfit⟩ := h
    (hn.trans (Nat.le_mul_of_pos_left n hb)) (Nat.mul_le_mul_left _ hl) A q hs hh
  rw [← mul_assoc] at hp
  have hbits := Nat.pow_le_pow_right (by decide : 0 < 2) hL
  refine ⟨S,r,N,u,hS,(eps_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))).trans hp,
    hr.trans hL,hN,hb'.trans hbits,hu,?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := hfit x hx
  exact ⟨z,fun i => (hz i).trans hbits,he⟩

#check freiman_height
#print axioms freiman_cubes
#print axioms freiman_height
end Cyclic.Orders.Coefficients
end
