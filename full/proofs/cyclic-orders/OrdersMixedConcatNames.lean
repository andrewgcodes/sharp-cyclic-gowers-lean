import OrdersMixedConcatMatch

/-! Encode all requested labels in one horizontal and one vertical tag. -/
noncomputable section
namespace Cyclic.Orders.Joint.Mixed
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Ordered (D Row)
open Stencil (boxes)
open Menu (eval)
variable {Y : ZMod p → Vec r} {W : Vec d} {U : Vec m}
open Walks (Palette)
open Digits (Tuple)
open Tests (Ask TrueAt Value)
open NearFour (Formal)
variable {n₀ s t : ℕ} {I : Type} [Fintype I] [AddCommGroup I]

section
variable {X H : Type}

lemma together (Q : Finset X) (hQ : Q.card ≤ k) (u : X → H → Idx n) :
    ∃ t : H → Idx (n*k), ∀ a b, t a = t b → ∀ i ∈ Q, u i a = u i b := by
  have hc : Fintype.card (Q → Idx n) ≤ 2^(n*k) := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hQ)
  let σ := Fin.castLE hc ∘ Fintype.equivFin (Q → Idx n)
  have h : Function.Injective σ :=
    (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  refine ⟨fun x => σ fun i => u i x,?_⟩
  intro a b he i hi
  exact congrFun (h he) ⟨i,hi⟩

#print axioms together
end

/-! One input tag and one suffix tag per role suffice.
The choice of tags is independent of the horizontal word. -/
section
variable {f : I → ZMod p → ZMod p → ℝ} (F : Family n e W f) (R : Private n s W f)

theorem combine {Q : Finset (Ask I)} (hQ : Q.card ≤ k)
    (hS : ∀ i ∈ Q, Tests.legal R.S i) (he : e ≤ n) :
    ∃ (u : ZMod p → Idx (n*k)) (v : ZMod p → Idx ((s+n)*k)),
      ∀ y z, v y = v z → ∀ w : Formal (ZMod p), w.Valid u →
        ∀ l, w.length ≤ 2^l →
          Tests.Good F.key R.V W (price n s l) (measured F R.q y z w) Q := by
  obtain ⟨u,hu⟩ := together Q hQ (horizontal F)
  obtain ⟨v,hv⟩ := together Q hQ (vertical F R)
  refine ⟨u,v,?_⟩
  intro y z h w hw l hl i hi
  exact valid F R he hl (hS i hi) (hw.mono fun a b hab => hu a b hab i hi) (hv y z h i hi)

variable {D : Tests.First j k m s W R.V F.key R.S} {A C : ℕ}
    (T : Tests.Second D A C)

theorem names (he : e ≤ n) (g : I × I → I) :
    ∃ (u : I → ZMod p → Idx (n*Tests.asks j)) (v : I → ZMod p → Idx ((s+n)*Tests.asks j)),
      ∀ a y z, v a y = v a z → ∀ w : Formal (ZMod p), w.Valid (u a) →
        ∀ l, w.length ≤ 2^l →
          Tests.Good F.key R.V W (price n s l) (measured F R.q y z w) (Tests.needs T a g) := by
  choose u v h using fun a => combine F R (Tests.bounded T a g)
    (fun i hi => (mem_filter.mp hi).2) he
  exact ⟨u,v,h⟩

#print axioms combine
#print axioms names
end

end Cyclic.Orders.Joint.Mixed
end
