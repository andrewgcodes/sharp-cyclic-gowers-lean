import OrdersRectMetricData
import OrdersCoefficientsUses

/-! Freezing the shifts turns all three partner choices into unary
corrections. Eq. (9) has one joint tail tag table for the whole x-input. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Sharp Coefficients Short Denom.Exact
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {m r n d L t k l K : ℕ} {T : Tab m r H (Q d)} {A : Finset V}
  {S : H → Prop} {M : H → Mat d V} {C : Balls V}
  (g : Drop.Metric.Controls C A t n L T S M)
  {u : H} {s : Samples H} {W : Fin k → V}

def j₁ (u : H) (s : Samples H) (a : H) := g.J1 (swapAt u s.1.2 a)
def j₂ (u : H) (s : Samples H) (b : H) := g.J2 (rot.symm (swapAt u s.2.1.2 b))
def j₃ (u : H) (s : Samples H) (c : H) := g.J3 (rot (swapAt u s.2.2.2 c))

def active (u : H) (s : Samples H) (a : H) := S a ∧ g.P (swapAt u s.1.2 a)
def N₁ (u : H) (s : Samples H) (a : H) := M a - j₁ g u s a
def N₂ (u : H) (s : Samples H) (b : H) := M b - j₂ g u s b - g.ref u
def N₃ (u : H) (s : Samples H) (c : H) := M c - j₃ g u s c

def Charge (K : ℕ) (W : Fin k → V) (u : H) :=
  ∀ a b c, g.P (a,b,c) → a+b+c = u → ∀ i, Near C t K W (rem g (a,b,c) (Pi.single i 1))

lemma assemble {a b c : H} (h : a+b+c = u) (s : Samples H) (v : Q d) :
    (N₁ g u s a + N₂ g u s b + N₃ g u s c) v =
      (g.J1 (a,b,c) v - j₁ g u s a v) + (g.J2 (a,b,c) v - j₂ g u s b v) +
      (g.J3 (a,b,c) v - j₃ g u s c v) + rem g (a,b,c) v := by
  simp only [N₁,N₂,N₃,rem,LinearMap.add_apply,LinearMap.sub_apply,h]
  abel

def fullCost (K : ℕ) := 4 * evalCost K + 3

lemma mixed (hC : Lift.Stable C) (hK : 2 ≤ K) (hd : d ≤ K) {a b : H}
    {F : H → Row r H (Q d)} (hF : ∀ x z, SmallVec (2^(K+K+1)) (F x z))
    (ht : allCorners g.P (fixBox u s a b))
    (hf : Hit C t K l (tests g) F (fixBox u s a b))
    (h₀ : Charge g K W u) (h₁ : Charge g K W (u+s.1.1))
    (h₂ : Charge g K W (u+s.2.1.1)) (h₃ : Charge g K W (u+s.2.2.1)) :
    active g u s a ∧ Target C t (fullCost K) (6*l) W (fun z y =>
      (N₁ g u s a + N₂ g u s b + N₃ g u s (u-a-b)) (F y z)) := by
  let c := u-a-b
  let x := fixBox u s a b
  have ht₁ : a+b+c = u := by unfold c; abel
  have ht₂ : b+c+a = u := by unfold c; abel
  have ht₃ : c+a+b = u := by unfold c; abel
  have hp : g.P (a,b,c) := ht.1.1
  refine ⟨⟨(g.mem _ _ _ hp).1,?_⟩,?_⟩
  · have he : b+c = u-a := by unfold c; abel
    rw [swapAt,← he]
    exact ht.1.2.1
  have e₁ : Target C t (evalCost K) (l+l) W (fun z y =>
      g.J1 (a,b,c) (F y z) - j₁ g u s a (F y z)) := by
    refine unary_error (x := x) (o := Equiv.refl _) (q := Prod.fst) (v := u+s.1.1)
      (first_aligned g) ht.1 ht₁ ?_ ?_ hf.1
    · change a+s.1.1+b+c = u+s.1.1
      rw [← ht₁]; abel
    rintro ⟨i,j,k⟩ h (eq|eq)
    · exact h₀ i j k h eq
    · exact h₁ i j k h eq
  have e₂ : Target C t (evalCost K) (l+l) W (fun z y =>
      g.J2 (a,b,c) (F y z) - j₂ g u s b (F y z)) := by
    refine unary_error (x := x) (o := rot) (q := fun v => v.2.1) (v := u+s.2.1.1)
      (second_aligned g) ht.2.1 ht₂ ?_ ?_ hf.2.1
    · change b+s.2.1.1+c+a = u+s.2.1.1
      rw [← ht₂]; abel
    rintro ⟨i,j,k⟩ h (eq|eq)
    · exact h₀ k i j h ((show k+i+j = i+j+k by abel).trans eq)
    · exact h₂ k i j h ((show k+i+j = i+j+k by abel).trans eq)
  have e₃ : Target C t (evalCost K) (l+l) W (fun z y =>
      g.J3 (a,b,c) (F y z) - j₃ g u s c (F y z)) := by
    refine unary_error (x := x) (o := rot.symm) (q := fun v => v.2.2) (v := u+s.2.2.1)
      (third_aligned g) ht.2.2 ht₃ ?_ ?_ hf.2.2
    · change c+s.2.2.1+a+b = u+s.2.2.1
      rw [← ht₃]; abel
    rintro ⟨i,j,k⟩ h (eq|eq)
    · exact h₀ j k i h ((show j+k+i = i+j+k by abel).trans eq)
    · exact h₃ j k i h ((show j+k+i = i+j+k by abel).trans eq)
  obtain ⟨A₁,hA₁,ha⟩ := e₁
  obtain ⟨A₂,hA₂,hb⟩ := e₂
  obtain ⟨A₃,hA₃,hc⟩ := e₃
  refine ⟨A₁ + A₂ + A₃,((hA₁.add hA₂).add hA₃).mono (by omega),fun z y => ?_⟩
  have hsmall : K+K+1 ≤ rowCost K :=
    (by unfold colCost; omega : K+K+1 ≤ colCost K).trans (Nat.le_add_left _ _)
  have he : Near C t (evalCost K) W (rem g (a,b,c) (F y z)) :=
    Near.eval hC (hK.trans (row_ge K)) (hd.trans (row_ge K)) _
      (fun i => (h₀ _ _ _ hp ht₁ i).mono (row_ge K)) ((hF y z).bits_mono hsmall)
  change Near _ _ _ _ ((N₁ g u s a + N₂ g u s b + N₃ g u s c) (F y z) -
    (A₁ z y + A₂ z y + A₃ z y))
  rw [assemble g ht₁,add_sub_right_comm,add_sub_add_comm,add_sub_add_comm]
  exact ((((ha z y).add (hb z y)).add (hc z y)).add he).mono (by unfold fullCost; omega)

#print axioms mixed
end Cyclic.Orders.Rect.Metric
end
