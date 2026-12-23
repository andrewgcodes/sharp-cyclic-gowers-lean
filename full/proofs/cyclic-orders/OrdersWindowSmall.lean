import OrdersWindowLine

/-! A small product of three cycles suffices for finding
a progression. The same restriction transfers every later predicate
on the values, including a progression fitted to the sample. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



open NearFour.Sweep (site)
variable {p m : ℕ} [Fact (Nat.Prime p)] [NeZero m]

variable [AddCommGroup V]

omit [Fintype V] in
theorem small (hm : m ≤ p) {D : Corners.Triple p → Prop} (f : Corners.Triple p → V)
    (hf : (Cube.values f).card ≤ m) (hp : eps n ≤ pr D) {R : V → Prop} (h : Lines D f R) :
    ∃ (A : Corners.Triple (2*m) → Prop) (q : Corners.Triple (2*m) → V),
      eps (n+4) ≤ pr A ∧ Lines A q R ∧
      (∀ y, ∃ x, q y = f x) ∧
      ∀ (P : V → Prop) (t : ℕ), eps t ≤ pr (fun i => A i ∧ P (q i)) →
        eps (t+(n+3)) ≤ pr (fun x => D x ∧ P (f x)) := by
  let b := fun x => (⟨f x,Cube.value_mem f x⟩ : ↥(Cube.values f))
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  have hc : size ↥(Cube.values f) * (3/(m:ℝ)) ≤ 3 := by
    rw [size,Fintype.card_coe,← mul_div_assoc,div_le_iff₀ hm',mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf) (by norm_num)
  obtain ⟨z,S,hS,hμ,hT⟩ := (trial hm).universal (by positivity) hc D b hp
  refine ⟨image S,f ∘ act z,image_large hμ,pull_lines h hS,fun y => ⟨_,rfl⟩,?_⟩
  intro P t ht
  apply hT (fun v => P v.val) t
  let A := fun i => S i ∧ P (f (draw z i))
  have hh : (fun i => image S i ∧ P ((f ∘ act z) i)) = image A := by
    funext y
    apply propext
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hP⟩
      exact ⟨i,⟨hi,by simpa only [Function.comp_apply,act_index] using hP⟩,rfl⟩
    rintro ⟨i,⟨hi,hP⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,by simpa only [Function.comp_apply,act_index] using hP⟩
  rw [hh] at ht
  change eps t ≤ pr A
  rw [image_mass]
  exact ht.trans (le_mul_of_one_le_left (pr_range _).1 (by norm_num))

#print axioms small
end Cyclic.Orders.Joint.Window
end
