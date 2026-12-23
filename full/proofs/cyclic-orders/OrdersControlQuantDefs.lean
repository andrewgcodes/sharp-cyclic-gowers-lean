import OrdersControlPeriod
import OrdersQuantDefs

/-! Quantitative suspension statements for complete blocks, with
and without an assumed prime period in the source group. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period.Quant
set_option autoImplicit false

def Poly (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ G : Model d,
    G.step = k → G.ChartBound ((2:ℝ)^B) →
    dim G ≤ 1+k*d ∧ (H G).step = k ∧ (H G).ChartBound ((2:ℝ)^(B^C)) ∧
    ∀ {N p : ℕ} [NeZero N] [NeZero p] {u : ZMod p → Vec d}, G.Polynomial u →
      ∀ {F}, G.Decoder 1 ((2:ℝ)^B) F → ∀ (t : ZMod N) (m : Fin (Gowers.copies N p)),
        ∃ g F', (H G).Linear N g ∧ (∀ n : ℕ, 0 < n → n < N → ¬integral ((H G).pow g n)) ∧
          (H G).Decoder 1 ((2:ℝ)^(B^C)) F' ∧ ∀ x : ZMod N,
            F' ((H G).orbit g x) = Gowers.pullTest t m.val (fun y : ZMod p => F (u y)) x

def Block (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ G : Model d,
    G.step = k → G.ChartBound ((2:ℝ)^B) →
    dim G ≤ 1+k*d ∧ (H G).step = k ∧ (H G).ChartBound ((2:ℝ)^(B^C)) ∧
    ∀ {N p : ℕ} [NeZero N] [NeZero p] {u : ℤ → Vec d}, G.Curve u →
      ∀ {F}, G.Decoder 1 ((2:ℝ)^B) F → ∀ (t : ZMod N) (m : Fin (Gowers.copies N p)),
        ∃ g F', (H G).Linear N g ∧ (∀ n : ℕ, 0 < n → n < N → ¬integral ((H G).pow g n)) ∧
          (H G).Decoder 1 ((2:ℝ)^(B^C)) F' ∧ ∀ x : ZMod N,
            F' ((H G).orbit g x) = Gowers.pullTest t m.val (fun y : ZMod p => F (u y.val)) x

end Cyclic.Orders.Nil.Period.Quant
