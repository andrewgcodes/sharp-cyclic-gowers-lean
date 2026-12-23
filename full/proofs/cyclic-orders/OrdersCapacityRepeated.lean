import OrdersCapacityReadout

/-! To isolate a drift, vary the clock over a large set. In
each of the remaining roles remember the small integral drift,
not the input label. The only varying labels in those roles
have zero drift. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset
open NearFour (Vec Lifts)
open NearFour.ShortGrid (Coeff graph)
open Menu (eval cost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {p r n H K C : ℕ} [NeZero p]
  {Z : ZMod p → Vec r}
variable {m k l : ℕ} {d : Fin 3 → ℕ}
    {x : Fin 3 → I → ZMod p} {ok : Fin 3 → I → Prop} {y : ∀ j, I → Coeff (d j)}
    (A : Chart.Data n K C Z)

def repeats (x : Fin 3 → I → ZMod p) (ok : Fin 3 → I → Prop)
    (y : ∀ j, I → Coeff (d j)) (k : ℕ) (j : Fin 3) (z : Coeff (d j)) :=
  ∃ S : Finset (ZMod p), p ≤ 2^k*S.card ∧
    ∃ a : Fin 3 → ZMod p, ∀ t ∈ S, ∃ i : I, x j i = t ∧ ok j i ∧ y j i = z ∧
      ∀ l, l ≠ j → y l i = 0 ∨ ok l i ∧ x l i = a l

def label (y : ∀ j, I → Coeff (d j)) (i : I) := fun j => y j i

def price (d : Fin 3 → ℕ) (m : ℕ) := (m+2)*∑ j, d j

omit [Fintype I] in
lemma labels (hy : ∀ j i a, (y j i a).natAbs ≤ 2^m) (S : Finset I) :
    (S.image (label y)).card ≤ 2^price d m := by
  let U := fun j => offsets (d j) m
  have hu : S.image (label y) ⊆ Fintype.piFinset U := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    refine Fintype.mem_piFinset.mpr (fun j => in_offsets _ ?_)
    intro a
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hy j i a
  apply (card_le_card hu).trans
  rw [Fintype.card_piFinset,price,mul_sum,← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod' (fun _ _ => offsets_card)

theorem isolate (h : ∃ i, A.χ i = 1)
    (hy : ∀ j i a, (y j i a).natAbs ≤ 2^m) (j : Fin 3) (z : Coeff (d j))
    (hr : repeats x ok y k j z) :
    Available (tupleTerms A x ok y) (readout A) j p (2^(k+price d m)) z := by
  obtain ⟨S,hS,a,he⟩ := hr
  choose f hx hg hz ho using fun t : S => he t.val t.property
  have hi : Function.Injective f := by
    intro s t hst
    exact Subtype.ext ((hx s).symm.trans ((congrArg (x j) hst).trans (hx t)))
  let T := univ.image f
  have hm : p ≤ 2^k*T.card := by
    unfold T
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
    exact hS
  rw [pow_add]
  apply fibre T hm (label y) _ (by convert labels hy T using 1; congr! 5) (fun i => stamp A (x j i))
  · intro i hi' i' hi'' e
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi''
    have hh := stamp_injective A h e
    exact congrArg f (Subtype.ext ((hx s).symm.trans (hh.trans (hx t))))
  · intro i hi'
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi'
    rw [reads A j _ (hg s),hz]
  intro i hi' i' hi'' e l hl
  obtain ⟨s,_,rfl⟩ := mem_image.mp hi'
  obtain ⟨t,_,rfl⟩ := mem_image.mp hi''
  have hu : y l (f s) = y l (f t) := congrFun e l
  rcases ho s l hl with h₀|⟨h₁,h₂⟩
  · rw [read_zero A l _ h₀,read_zero A l _ (hu.symm.trans h₀)]
  rcases ho t l hl with h₀|⟨h₃,h₄⟩
  · rw [read_zero A l _ (hu.trans h₀),read_zero A l _ h₀]
  rw [reads A l _ h₁,reads A l _ h₃,h₂,h₄,hu]

#print axioms isolate
end Cyclic.Orders.Joint.Capacity
end
