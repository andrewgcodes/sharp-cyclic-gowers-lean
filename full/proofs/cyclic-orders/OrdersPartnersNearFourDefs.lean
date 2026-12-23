import OrdersNearFourDefs

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Sharp (eps Z)
open scoped Pointwise

def partDiff {G X : Type} [AddCommGroup G] (S : Finset G) (u : G → X) : Finset G :=
  ((S ×ˢ S).filter (fun z => u z.1 = u z.2)).image fun z => z.1 - z.2

lemma mem_partDiff {G X : Type} [AddCommGroup G] {S : Finset G} {u : G → X} {z : G} :
    z ∈ partDiff S u ↔ ∃ x ∈ S, ∃ y ∈ S, u x = u y ∧ x-y = z := by
  simp only [partDiff,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

def Shared : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → d ≤ A*n →
    ∀ {I J X Y : Type} [Fintype I] [Fintype J] (S : Finset (Z d)), S.Nonempty →
    (S+S).card ≤ 2^(A*n)*S.card → (∀ x ∈ S, ∀ i, (x i).natAbs ≤ 2^(A*n)) →
    ∀ (p : Law I) (q : Law J) (E : I × J → Prop), eps (A*n) ≤ (p.prod q).probability E →
    ∀ (u : I → Z d → X) (v : J → Z d → Y), (∀ i, (S.image (u i)).card ≤ 2^(A*n)) →
    (∀ j, (S.image (v j)).card ≤ 2^(A*n)) →
    ∃ T ⊆ S, S.card ≤ 2^(C*n)*T.card ∧ ∃ E' : I × J → Prop, (∀ z, E' z → E z) ∧
      eps (C*n) ≤ (p.prod q).probability E' ∧
      ∀ z, E' z → ∀ x ∈ T, ∀ y ∈ T, x-y ∈ (2^(C*n)) • (partDiff S (u z.1) ∪ partDiff S (v z.2))

def SharedEvent : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d : ℕ}, 2 ≤ n → d ≤ A*n →
    ∀ {Ω I J X Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
      [Fintype J] [Nonempty J] (S : Finset (Z d)), S.Nonempty →
    (S+S).card ≤ 2^(A*n)*S.card → (∀ x ∈ S, ∀ i, (x i).natAbs ≤ 2^(A*n)) →
    ∀ (i : Ω → I) (j : Ω → J), (∀ P : I × J → Prop, Cube.pr (fun w => P (i w,j w)) = Cube.pr P) →
    ∀ E : Ω → Prop, eps (A*n) ≤ Cube.pr E →
    ∀ (u : I → Z d → X) (v : J → Z d → Y), (∀ a, (S.image (u a)).card ≤ 2^(A*n)) →
    (∀ b, (S.image (v b)).card ≤ 2^(A*n)) →
    ∃ T ⊆ S, S.card ≤ 2^(C*n)*T.card ∧ ∃ E' : Ω → Prop, (∀ z, E' z → E z) ∧
      eps (C*n) ≤ Cube.pr E' ∧
      ∀ z, E' z → ∀ x ∈ T, ∀ y ∈ T, x-y ∈ (2^(C*n)) • (partDiff S (u (i z)) ∪ partDiff S (v (j z)))

end Cyclic.Orders.NearFour
end
