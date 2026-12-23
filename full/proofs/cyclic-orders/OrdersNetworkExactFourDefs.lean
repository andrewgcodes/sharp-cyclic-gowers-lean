import OrdersNearFourDefs

/-! The signed experiment reveals one balanced sum and one bit.
The continuation is required on every support witnessed by those two
observations, not on a conditioning by the other individual labels. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}

def depth (r : ℕ) := r/16+1
def failure (r : ℕ) : ℝ := 1/(256*2^(r/16))

def first (k : ℕ) : Tree ω k → ω :=
  Nat.rec (motive:=fun k => Tree ω k → ω) id (fun _ f x => f x.1) k

def sign (k : ℕ) : Fin (2^k) → ℤ :=
  Nat.rec (motive:=fun k => Fin (2^k) → ℤ) (fun _ => 1)
    (fun k f => Fin.append f (fun i => -f i) ∘
      finCongr (show 2^(k+1)=2^k+2^k by rw [pow_succ,mul_two])) k

def leaf (k : ℕ) : Tree ω k → Fin (2^k) → ω :=
  Nat.rec (motive:=fun k => Tree ω k → Fin (2^k) → ω) (fun z _ => z)
    (fun k f z => Fin.append (f z.1) (f z.2) ∘
      finCongr (show 2^(k+1)=2^k+2^k by rw [pow_succ,mul_two])) k

def Retention : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧
    ∀ {G : Type} [AddCommGroup G] {n N : ℕ}, 1 ≤ n → N ≤ A*n →
      ∀ S : Finset G, S.Nonempty → (S-S).card ≤ 2^(A*n)*S.card →
      ∀ state : ℕ → Law ↥S → Prop, (∀ μ, state 0 μ) →
      (∀ r < N, ∀ μ, state r μ →
        ∃ good : Tree ↥S (depth r) → Prop,
          (powerLaw μ (depth r)).probability (fun w => ¬good w) ≤ failure r ∧
          ∀ (z : G) (ν : Law ↥S), (∀ i, 0 < ν.mass i →
            ∃ w, 0 < (powerLaw μ (depth r)).mass w ∧ good w ∧
              walk (fun i : ↥S => i.val) (depth r) w = z ∧ first (depth r) w = i) →
            state (r+1) ν) →
      ∃ ν, state N ν ∧ S.card ≤ 2^(C*n)*(univ.filter (fun i => 0 < ν.mass i)).card

end Cyclic.Orders.NearFour.Exact
end
