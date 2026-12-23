import OrdersFractionPopular

/-! Two lists with at most 2^m possible entries
per row and column give a joint alphabet of at most
2^(2m+n+1) labels on a set of density at least 2^(-n-1). -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Y I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq I] {n m : ℕ}


lemma low_row (B : Y → Finset I) (A : Finset I) (ha : A.card ≤ 2^m) (n : ℕ) :
    pr (fun y => ∃ i ∈ A, i ∈ B y ∧ i ∉ common B (m+(n+1))) ≤ eps (n+1) := by
  let k := m+(n+1)
  have h (i : A) : pr (fun y => i.val ∈ B y ∧ i.val ∉ common B k) ≤ eps k := by
    by_cases hi : i.val ∈ common B k
    · simp [hi,pr,Law.probability,(eps_pos _).le]
    exact (Cube.pr_mono (fun _ hx => hx.1)).trans (low_frequency B k hi)
  refine (Cube.pr_mono ?_).trans ((Cube.pr_union_bound h).trans ?_)
  · rintro y ⟨i,h₁,h₂,h₃⟩
    exact ⟨⟨i,h₁⟩,h₂,h₃⟩
  rw [Counting.size,Fintype.card_coe,show k=m+(n+1) from rfl,eps,eps,pow_add]
  have he : (A.card:ℝ) ≤ 2^m := by exact_mod_cast ha
  field_simp
  exact he

theorem joint_alphabet {D : X × Y → Prop} (hd : eps n ≤ pr D)
    (A : X → Finset I) (B : Y → Finset I) (ha : ∀ x, (A x).card ≤ 2^m)
    (hb : ∀ y, (B y).card ≤ 2^m) (f : X → Y → I)
    (hf : ∀ x y, D (x,y) → f x y ∈ A x ∧ f x y ∈ B y) :
    ∃ S : Finset I, S.card ≤ 2^(2*m+n+1) ∧
      eps (n+1) ≤ pr (fun z : X × Y => D z ∧ f z.1 z.2 ∈ S) := by
  let S := common B (m+(n+1))
  have he : pr (fun z : X × Y => D z ∧ f z.1 z.2 ∉ S) ≤ eps (n+1) := by
    rw [Cube.pr_pair (fun x y => D (x,y) ∧ f x y ∉ S)]
    refine Law.avg_of_le _ (fun x _ => (Cube.pr_mono ?_).trans (low_row B (A x) (ha x) n))
    exact fun y h => ⟨f x y,(hf x y h.1).1,(hf x y h.1).2,h.2⟩
  refine ⟨S,?_,le_trans ?_ (Cube.pr_subtract (Q:=fun z => f z.1 z.2 ∈ S) hd he)⟩
  · rw [show 2*m+n+1 = m+(m+(n+1)) by omega]
    exact common_card B hb _
  rw [Ordered.eps_add',show eps 1=1/2 by norm_num [eps]]
  linarith

#print axioms low_row
#print axioms joint_alphabet

end Cyclic.Orders.Joint.Fraction
end
