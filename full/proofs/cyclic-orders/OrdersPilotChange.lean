import OrdersPilotSample

/-! Bring the partner draws back to ambient variables. Each
partner position is then a fixed translate of the anchor. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pilot
open Finset Counting
open Cube (pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [Fintype H] [Fintype X] [Nonempty X]
  {n k : ℕ}

abbrev Pattern (H : Type) (k : ℕ) := Fin k → H × H

def partner (a : H) (u : Pattern H k) (i : Fin k) := a + (u i).2 - (u i).1

def record (A : H → Prop) (a : H) (u : Pattern H k) :=
  A a ∧ ∀ i, A (partner a u i) ∧ A (u i).1 ∧ A (u i).2

def shift (H : Type) [AddCommGroup H] (k : ℕ) :
    (H × (Fin k → H)) × (Fin k → H) ≃ H × Pattern H k where
  toFun z := (z.1.1,fun i => (z.2 i,z.2 i+(z.1.2 i-z.1.1)))
  invFun z := ((z.1,partner z.1 z.2),fun i => (z.2 i).1)
  left_inv z := by
    refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl
    change z.1.1+(z.2 i+(z.1.2 i-z.1.1))-z.2 i = z.1.2 i
    abel
  right_inv z := by
    refine Prod.ext rfl (funext fun i => Prod.ext rfl ?_)
    change (z.2 i).1 + (z.1+(z.2 i).2-(z.2 i).1-z.1) = (z.2 i).2
    abel

def price (n k : ℕ) := 1+n*(k+1)+limit n k*k

theorem patterns (A : H → Prop) [Nonempty (Subtype A)] (ha : eps n ≤ pr A)
    (W : (Fin k → H) → Prop)
    (hw : 99/100 ≤ pr (fun a : Fin k → Subtype A => W (fun i => a i))) :
    eps (price n k) ≤ pr (fun z : H × Pattern H k =>
      record A z.1 z.2 ∧ W (partner z.1 z.2)) := by
  let E := fun z : H × (Fin k → H) => A z.1 ∧ (∀ i, A (z.2 i)) ∧ W z.2 ∧
    ∀ i, multiple A (eps (limit n k)) (z.2 i-z.1)
  let U := fun (z : H × (Fin k → H)) (c : Fin k → H) =>
    E z ∧ ∀ i, A (c i) ∧ A (c i+(z.2 i-z.1))
  have hh (z) (hz : E z) : eps (limit n k)^k ≤ pr (U z) := by
    simp only [U,hz,true_and]
    rw [Response.pr_all (fun i c => A c ∧ A (c+(z.2 i-z.1)))]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s:=univ) (f:=fun _ : Fin k => eps (limit n k))
        (fun _ _ => (eps_pos _).le) (fun i _ => hz.2.2.2 i)
  rw [price,Ordered.eps_add',Ordered.eps_add',eps_pow,eps_pow,
    show eps 1 = 1/2 by norm_num [eps],← Ordered.pr_bij (shift H k)]
  refine ((mul_le_mul_of_nonneg_right (sample A ha W hw)
    (pow_nonneg (eps_pos _).le _)).trans (Cube.pr_partial E U hh)).trans (Cube.pr_mono ?_)
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨ha',hb,hw',_⟩,hc⟩
  have h : partner a (fun i => (c i,c i+(b i-a))) = b := by
    funext i
    change a+(c i+(b i-a))-c i=b i
    abel
  change record A a (fun i => (c i,c i+(b i-a))) ∧ W (partner a (fun i => (c i,c i+(b i-a))))
  rw [record,h]
  exact ⟨⟨ha',fun i => ⟨hb i,hc i⟩⟩,hw'⟩

#print axioms patterns
end Cyclic.Orders.Joint.Pilot
end
