import OrdersDenomFillingCancel

/-! Transfer the all-input primitive estimate to a sparse formal
relation on a prime-power group. The prime threshold depends only
on the cube dimension and the number of terms. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Moments
open scoped Classical BigOperators
set_option autoImplicit false
variable {k u t a b p d N D : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]

namespace Filling

def Lattice (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {b N D : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    (B : Balls V), Short.Lift.Stable B → ∀ R : Params k (Fin b → ℤ) → V,
    (∀ i c y, B.near D (R (grow i c y) - R c - R (tail i c y))) →
    (∀ (σ : Equiv.Perm (Fin k)) c, B.near D (R (c.1 ∘ σ,c.2) - R c)) →
    ∃ f : (Fin b → ℤ) → V, ∀ c : Params k (Fin b → ℤ),
      (∀ j, (c.2 j).natAbs ≤ 2^N) → (∀ i j, (c.1 i j).natAbs ≤ 2^N) →
      B.near ((b+N+2)^C*D) (R c - alt (fun w => f (slot w c)))

def Statement (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, ∃ P : ℕ, ∀ {p a b : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (B : Balls V), Short.Lift.Stable B →
    ∀ {D : ℕ} (R : Params k (Domain p a b) → V),
      (∀ i c y, B.near D (R (grow i c y) - R c - R (tail i c y))) →
      (∀ (σ : Equiv.Perm (Fin k)) c, B.near D (R (c.1 ∘ σ,c.2) - R c)) →
      ∀ {u : ℕ}, u ≤ t → ∀ (c : Fin u → Params k (Domain p a b)) (q : Fin u → ℚ),
        (∑ i, q i • alt (fun w => (Pi.single (slot w (c i)) 1 : Domain p a b → ℚ))) = 0 →
        B.near ((t+2)^C*D) (∑ i, q i • R (c i))

def exponent (k C : ℕ) := 1 + (2 + (k+2)*5)*C

theorem cost_bound (hu : u ≤ t) (k C D : ℕ) :
    u * ((size k u + (budget k t)^5 + 2)^C*D) ≤ (t+2)^(exponent k C)*D := by
  have h₁ : k+1 ≤ (t+2)^(k+1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : budget k t ≤ (t+2)^(k+2) := by
    rw [pow_succ' _ (k+1)]
    exact Nat.mul_le_mul_left _ h₁
  have h₃ : 2 ≤ budget k t := by unfold budget; nlinarith
  have h₄ : size k u ≤ budget k t := Nat.mul_le_mul_right _ (by omega)
  have h₅ : budget k t ≤ (budget k t)^5 := Nat.le_self_pow (by decide) _
  have h₆ : size k u + (budget k t)^5 + 2 ≤ (t+2)^(2 + (k+2)*5) := by
    rw [pow_add,pow_mul]
    have ha : 3 ≤ (t+2)^2 := by nlinarith
    apply le_trans _ (Nat.mul_le_mul ha (Nat.pow_le_pow_left h₂ 5))
    omega
  rw [exponent,pow_add,pow_one,pow_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right D (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₆ _))

theorem bridge (k : ℕ) (h : Lattice k) : Statement k := by
  obtain ⟨C,_,hl⟩ := h
  refine ⟨exponent k C,Nat.le_add_right _ _,fun t => ⟨2^(budget k t)^5+1,?_⟩⟩
  intro p a b hp hbig V _ _ B hb D R hs hπ u hu c q hq
  obtain ⟨g,L,hx,hh,hL,hv⟩ := lattice_lift (t:=t) (by omega : 2^(budget k t)^5 < p) hu c
  obtain ⟨h₁,h₂⟩ := cochain_pull B R L hs hπ
  obtain ⟨f,hf⟩ := hl (N:=(budget k t)^5) B hb _ h₁ h₂
  refine B.mono (cost_bound hu k C D) (sum_cost B hb R c g hv q (by simpa [formal,Pi.single_apply,funext_iff,alt,Finset.sum_apply] using hq) f ?_)
  intro i
  have he := hf (g i) (hx i) (hh i)
  rwa [Function.comp_apply,hL] at he

#print axioms cost_bound
#print axioms bridge
end Filling
end Cyclic.Orders.Agreement
end
