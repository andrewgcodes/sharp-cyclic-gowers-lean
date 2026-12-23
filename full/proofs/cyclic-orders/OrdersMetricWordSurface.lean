import OrdersMetricWordLaw
import OrdersReturnNearFourFreeze

/-! Freeze one total and the independent partners.
The multiplier clears the base total and the three shifted
totals. Every live first coordinate still has its original
row agreement. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset Sharp
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open ScaledPair (Selection Second Working)
variable {Y : ZMod p → Vec r}

section
variable [NeZero p]
def values (B : AxisFamily n Y) (s : ZMod p → Slot p j G) :
    ZMod p → Fin B.m → ℕ → G := fun x => unaryValue B (s x)

structure Surface (j e : ℕ) (B : AxisFamily n Y) (F : ZMod p → ZMod p → G) (U : Control G) (T : ZMod p → Prop) where
  v : ZMod p
  s : ZMod p → Slot p j G
  f : ∀ a, (s a).F = F a
  g : ZMod p → Fin B.m → ℕ → G
  h : ZMod p → Fin B.m → ℕ → G
  w : Fin B.m → ℕ → G
  E : ZMod p × ZMod p → Prop
  pop : eps n ≤ pr E
  keep : ∀ a b, E (a,b) → T a
  live : ∀ a b, E (a,b) → Compatible n e Y U (s a) ∧ Usable B (s a) ∧
    ∀ i t, t ≤ B.M i → Small (e+5) U
      (values B s a i t + g b i t + h (v-a-b) i t - w i t)


end

variable [Fact (Nat.Prime p)] {F : ZMod p → ZMod p → G} {S : ZMod p → Prop}
    {q h h' a c N B O H J : ℕ} {π : Vec r →+ G}
    {P : Selection π F S q s h' L a c N B}

theorem surface (T : Second π F P h j l O H J) (Y : AxisFamily n P.Y) (hn : 1 ≤ n)
    (hl : 4*n ≤ l) (hs : eps n ≤ pr (Working T Y)) :
    ∃ (d : ℕ) (U : Fin d → G) (Q : ℕ), d ≤ 4*J ∧ 1 ≤ Q ∧ Q ≤ 2^(4*H+a) ∧
    Nonempty (Surface j (4*H+O) Y (fun x => Q • F x) ⟨r,d,π,U⟩ P.T) := by
  obtain ⟨v,w,hp⟩ := NearFour.PairProof.freeze_box hs
  obtain ⟨d,U,D,hd,hD,hD',rule⟩ := make_law T hl v (v+w.1.1) (v+w.2.1.1) (v+w.2.2.1)
  let A := fun x => (D*P.D) • F x
  let R := fun x => D • T.ref x
  let V : Control G := ⟨r,d,π,U⟩
  let f := leg A R T.i T.j T.k v w.1.2
  let g := leg A R T.j T.k T.i v w.2.1.2
  let h := leg A R T.k T.i T.j v w.2.2.2
  let K := fun i (k : ℕ) => (reference n P.Y (k • Y.v i)).eval (R v)
  let Good := atFour v (v+w.1.1) (v+w.2.1.1) (v+w.2.2.1)
  have h₀ : Good v := Or.inl rfl
  have h₁ : Good (v+w.1.1) := Or.inr (Or.inl rfl)
  have h₂ : Good (v+w.2.1.1) := Or.inr (Or.inr (Or.inl rfl))
  have h₃ : Good (v+w.2.2.1) := Or.inr (Or.inr (Or.inr rfl))
  refine ⟨d,U,D*P.D,hd,Nat.mul_pos hD P.lo,by rw [pow_add];exact Nat.mul_le_mul hD' P.hi,
    ⟨⟨v,f,fun _ => rfl,values Y g,values Y h,K,_,hp,?_,?_⟩⟩⟩
  · intro a b hz
    exact (T.onRows _ hz.1.1.1).1
  intro a b hz
  let c := v-a-b
  have hab : a+b+c = v := by unfold c;abel
  obtain ⟨⟨ha,hb,hc⟩,hparts⟩ := hz
  have hr : BaseTest n (4*H+O) P.Y V (f a) (g b) (h c) (R v) := by
    intro i j k x hi hj hk wi wj wk wx ei ej ek
    have hh := rule a b c ha.1 (hab.symm ▸ h₀) i j k x hi hj hk wi wj wk wx ei ej ek
    rw [hab] at hh
    exact hh
  have hA : Side (4*H+O) Y V (f a) (g b) (h c) (R v) :=
    rule.side hab ha h₀ h₁ (hparts 0) rfl rfl rfl rfl
  have hB : Side (4*H+O) Y V (g b) (h c) (f a) (R v) :=
    rule.next.side (show b+c+a=v by rw [← hab]; abel) hb h₀ h₂ (hparts 1) rfl rfl rfl rfl
  have hC : Side (4*H+O) Y V (h c) (f a) (g b) (R v) :=
    rule.next.next.side (show c+a+b=v by rw [← hab]; abel) hc h₀ h₃ (hparts 2) rfl rfl rfl rfl
  exact ⟨hA.check,hA.usable,joint hr hn hA hB hC⟩

#print axioms surface

end Cyclic.Orders.Joint.MetricWord
end
