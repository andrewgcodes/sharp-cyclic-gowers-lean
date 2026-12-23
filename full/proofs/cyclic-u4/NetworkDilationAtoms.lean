import NetworkDilationKernel

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable {X Y Z : Type} [Fintype X] {A : Finset H}

lemma exists_value {f : X → Y} {y : Y} (h : y ∈ values f) : ∃ x, f x = y := by
  obtain ⟨x,_,he⟩ := mem_image.mp h
  exact ⟨x,he⟩

lemma values_image (f : X → Y) [DecidableEq Y] : values f = univ.image f := by
  ext y
  exact ⟨fun h => by obtain ⟨x,e⟩ := exists_value h; exact mem_image.mpr ⟨x,mem_univ _,e⟩,
    fun h => by obtain ⟨x,_,rfl⟩ := mem_image.mp h; exact Cube.value_mem _ _⟩

lemma card_values (f : X → Y) (S : Finset Y) (h : ∀ x, f x ∈ S) :
    (values f).card ≤ S.card := by
  apply card_le_card
  intro y hy
  obtain ⟨x,rfl⟩ := exists_value hy
  exact h x

lemma value_factor (f : X → Y) (g : Y → Z) :
    (values (fun x => g (f x))).card ≤ (values f).card :=
  (card_values _ ((values f).image g) (fun x => mem_image_of_mem g (Cube.value_mem f x))).trans
    card_image_le

lemma pair_values (f : X → Y) (g : X → Z) :
    (values (fun x => (f x,g x))).card ≤ (values f).card * (values g).card :=
  (card_values _ (values f ×ˢ values g)
    (fun x => mem_product.mpr ⟨Cube.value_mem f x,Cube.value_mem g x⟩)).trans_eq (card_product _ _)

lemma joint_values {J : Type} (f : X → Y) (g : X → Z) (op : Y → Z → J) :
    (values (fun x => op (f x) (g x))).card ≤ (values f).card * (values g).card :=
  (value_factor (fun x => (f x,g x)) (Function.uncurry op)).trans (pair_values f g)

theorem large_atom [Nonempty X] (f : X → Y) (h : (values f).card ≤ T) :
    ∃ (S : Finset X) (x₀ : X), Fintype.card X ≤ T*S.card ∧ x₀ ∈ S ∧
      ∀ x ∈ S, f x = f x₀ := by
  let fibre y := univ.filter (fun x => f x = y)
  have hn : (values f).Nonempty := ⟨_,Cube.value_mem f (Classical.arbitrary X)⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image (values f) (fun y => (fibre y).card) hn
  obtain ⟨x₀,rfl⟩ := exists_value hy
  refine ⟨fibre (f x₀),x₀,?_,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun _ he => (mem_filter.mp he).2⟩
  have hc : (univ : Finset X) ⊆ (values f).biUnion fibre := by
    intro x _
    exact mem_biUnion.mpr ⟨f x,Cube.value_mem f x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [← card_univ]
  apply ((card_le_card hc).trans card_biUnion_le).trans
  exact (sum_le_sum hmax).trans (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ h)

lemma dense_pos (ha : Fintype.card H ≤ T * A.card) : 0 < A.card :=
  Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le ha)

lemma char_card (χ : H →+ G) {c : G} (h : ∀ a ∈ A, χ a = c) :
    (values χ).card * A.card ≤ Fintype.card H := by
  have hex (v : ↥(values χ)) := exists_value v.property
  choose r hr using hex
  let f := fun p : (↥(values χ)) × ↥A => r p.1 + p.2.val
  have hi : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨v,y⟩ e
    change r u + x.val = r v + y.val at e
    have he := congrArg χ e
    rw [map_add,map_add,hr,hr,h _ x.property,h _ y.property] at he
    have huv : u = v := Subtype.ext (add_right_cancel he)
    subst v
    exact Prod.ext rfl (Subtype.ext (add_left_cancel e))
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hi

lemma char_vanish (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0) (ht : T < p)
    (χ : H →+ G) (ha : Fintype.card H ≤ T * A.card) {c : G} (h : ∀ a ∈ A, χ a = c) :
    χ = 0 := by
  by_contra he
  have hm := Short.Lift.char_image hp hann χ he
  exact ht.not_ge (hm.trans (Nat.le_of_mul_le_mul_right ((char_card χ h).trans ha) (dense_pos ha)))

omit [Fintype H] in
lemma diff_shift (A : Finset H) (a : H) :
    (A.image (fun x => x-a)).card = A.card :=
  card_image_of_injective _ sub_left_injective

/-- If a map of lifts has a dense fibre, the entire fibre difference span
is generated inside the small integer part of its kernel. -/
theorem fibre_span (hb : 0 ≤ B) (z : H → Q d) (χ : H →+ Tor d) (W : Space d)
    (ha : Fintype.card H ≤ T * A.card) (a : H)
    (hz : ∀ x ∈ A, z x - z a ∈ W ∧ Bound B (z x - z a) ∧
      res d (z x - z a) = χ (x-a)) :
    ∀ x ∈ A, z x - z a ∈ shortSpan W ((6*T+3)*B) := by
  have hon : On χ W B (A.image (fun x => x-a)) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨_,hz x hx⟩
  intro x hx
  exact kernel_at hb hon (by rw [diff_shift]; exact ha)
    (hz x hx).1 (hz x hx).2.1 (hz x hx).2.2

#print axioms char_vanish
#print axioms fibre_span

end Cyclic.Network.Dilation
end
