import OrdersActivationZero

/-! The selected columns have fixed presentations in actual
letters, with one common positive multiplier for every input. -/
noncomputable section
namespace Cyclic.Orders.Joint.Activation
open Finset
open Menu (eval cost)
open Denom.Exact (IBox ev)
open NearFour.Exact (sums sums_iff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X V G I J : Type} [AddCommGroup V] [AddCommGroup G]
  {k b n d m : ℕ}

structure ListData (q : X → V) (n m : ℕ) where
  d : ℕ
  rank : d ≤ m
  U : Fin d → V
  D : ℕ
  pos : 1 ≤ D
  bound : D ≤ 2^(2*n)
  source : Fin d → Fin (2^n) → Option X
  realizes : ∀ i, U i = ∑ j, fill q (source i j)
  contains : ∀ x, IBox (8*n) U (D • q x)

theorem presented (q : X → V) {P : Fin d → V} (hn : 2 ≤ n)
    (hq : ∀ x, IBox (b*n) P (q x)) (hd : (b+7)*d+1 ≤ (2^n)^3) :
    Nonempty (ListData q n ((b+7)*d)) := by
  let S := Set.range (fill q)
  have h₀ : 0 ∈ S := ⟨none,rfl⟩
  have hs : ∀ x ∈ S, IBox (b*n) P x := by
    rintro _ ⟨x,rfl⟩
    cases x with
    | none => exact IBox.zero _ _
    | some x => exact hq x
  obtain ⟨j,hj,U,D,hD,hD',hu,h⟩ := Short.box_generators b hn h₀ P hs hd
  have hh (i) : ∃ f : Fin (2^n) → Option X, U i = ∑ a, fill q (f a) := by
    obtain ⟨g,hg,he⟩ := (sums_iff _).mp (hu i)
    choose f hf using hg
    exact ⟨f,he.symm.trans (sum_congr rfl (fun i _ => (hf i).symm))⟩
  choose f hf using hh
  exact ⟨⟨j,hj,U,D,hD,hD',f,hf,fun x => h _ ⟨some x,rfl⟩⟩⟩

namespace ListData
variable {q : X → V} (A : ListData q n m)

def images (P : X → G) (i : Fin A.d) := ∑ j, fill P (A.source i j)

lemma columns : A.images q = A.U := funext fun i => (A.realizes i).symm

end ListData
#print axioms presented
end Cyclic.Orders.Joint.Activation
end
