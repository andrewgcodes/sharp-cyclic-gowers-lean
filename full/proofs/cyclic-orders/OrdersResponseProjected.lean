import OrdersResponsePlanes

/-! Fit a joint vector chart on a projected pair, keeping the
third label through its actual conditional density. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℝ V]
  {n k : ℕ}

def first (H : Type) : ((H × H) × H) ≃ Point H where
  toFun z := (z.2,z.1.1,z.1.2)
  invFun z := ((z.2.1,z.2.2),z.1)
  left_inv _ := rfl
  right_inv _ := rfl

def second (H : Type) : ((H × H) × H) ≃ Point H where
  toFun z := (z.1.1,z.2,z.1.2)
  invFun z := ((z.1,z.2.2),z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def third (H : Type) : ((H × H) × H) ≃ Point H := Equiv.prodAssoc H H H

omit [AddCommGroup H] in
def rowDom (e : ((H × H) × H) ≃ Point H) (E : Point H → Prop) (z : H × H) :=
  ∃ a, E (e (z,a))

omit [Module ℝ V] in
theorem shrink {D S : H × H → Prop} {F : H → H → V}
    (h : Separate D F) (hs : ∀ z, S z → D z) : Separate S F :=
  ⟨fun i a b c d ha hb hc hd => h.1 i a b c d (hs _ ha) (hs _ hb) (hs _ hc) (hs _ hd),
   fun i a b c d ha hb hc hd => h.2 i a b c d (hs _ ha) (hs _ hb) (hs _ hc) (hs _ hd)⟩

omit [Module ℝ V] in
theorem stack {D : H × H → Prop} {R : Fin k → H → H → V}
    (h : ∀ i, Separate D (R i)) : Separate D (fun a b i => R i a b) := by
  constructor
  · intro j a b c d ha hb hc hd he
    exact funext fun i => (h i).1 j a b c d ha hb hc hd he
  intro j a b c d ha hb hc hd he
  exact funext fun i => (h i).2 j a b c d ha hb hc hd he

theorem projected (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ M : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ (e : ((ZMod p × ZMod p) × ZMod p) ≃ Point (ZMod p))
      {D : Point (ZMod p) → Prop} {F : ZMod p → ZMod p → V},
      eps (A*t^b) ≤ pr D → Separate (rowDom e D) F →
      ∃ E, (∀ z, E z → D z) ∧ eps ((C+A+1)*t^b) ≤ pr E ∧
        Chart (C*t^b) (C*t^(b+1)) (rowDom e E) F := by
  obtain ⟨C,hC,H₀⟩ := choose_chart (V:=V) b hb (A+1) (by omega)
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨M,hM⟩ := H₀ t ht
  refine ⟨M,?_⟩
  intro p _ hp e D F hD hF
  let P := fun S => Chart (C*t^b) (C*t^(b+1)) S F
  have hl : A*t^b+1 ≤ (A+1)*t^b := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
  obtain ⟨S,hS,hs,hp'⟩ := pull_projection (fun z => D (e z))
    (hD.trans_eq (Ordered.pr_bij e D).symm) P (fun _ _ h => Chart.restrict h)
    (m:=C*t^b) (fun U hu hq => hM hp U F ((eps_le hl).trans hq) (shrink hF hu))
  let E := fun z => S (e.symm z)
  refine ⟨E,fun z hz => by simpa only [Equiv.apply_symm_apply] using hS (e.symm z) hz,
    ?_,Chart.restrict hp' ?_⟩
  · rw [show C+A+1=C+(A+1) by omega,add_mul]
    exact (eps_le (Nat.add_le_add_left hl _)).trans
      (hs.trans_eq (Ordered.pr_bij e.symm S).symm)
  rintro z ⟨a,ha⟩
  exact ⟨a,by simpa only [E,Equiv.symm_apply_apply] using ha⟩

#print axioms projected
end Cyclic.Orders.Joint.Response
end
