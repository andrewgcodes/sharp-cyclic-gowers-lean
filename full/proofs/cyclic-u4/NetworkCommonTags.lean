import NetworkCommonAlphabet

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects)
namespace Common
variable {A : Finset V} {e m : ℕ} {K : ℝ}

variable {X Y : Type}

omit [AddCommGroup H] in
lemma factors (f : H → X) (g : X → Y) : len (values (fun x => g (f x))) ≤ len (values f) := by
  change len (values (g ∘ f)) ≤ _
  unfold Cube.values
  rw [← image_image]
  exact Cube.len_image _ _

lemma representatives (f : H → X) :
    ∃ r : H → H, (∀ x, f (r x) = f x) ∧ len (values r) ≤ len (values f) := by
  have h (u : X) : ∃ y, u ∈ values f → f y = u := by
    by_cases hu : u ∈ values f
    · obtain ⟨y,_,rfl⟩ := mem_image.mp hu
      exact ⟨y,fun _ => rfl⟩
    · exact ⟨0,fun h' => (hu h').elim⟩
  choose g hg using h
  exact ⟨fun x => g (f x),fun x => hg _ (Cube.value_mem f x),factors f g⟩

omit [AddCommGroup H] in
lemma of_value {f : H → X} {x : X} (h : x ∈ values f) : ∃ y, f y = x := by
  obtain ⟨y,_,e⟩ := mem_image.mp h
  exact ⟨y,e⟩

omit [AddCommGroup H] in
lemma pair_len (f : H → X) (g : H → Y) :
    len (values (fun x => (f x,g x))) ≤ len (values f) * len (values g) := by
  rw [← Cube.len_prod]
  apply Cube.len_mono
  intro p hp
  obtain ⟨x,rfl⟩ := of_value hp
  exact mem_product.mpr ⟨Cube.value_mem f x,Cube.value_mem g x⟩

omit [AddCommGroup H] in
lemma pair_cost {f : H → X} {g : H → Y} {a b : ℝ}
    (hf : len (values f) ≤ a) (hg : len (values g) ≤ b) :
    len (values (fun x => (f x,g x))) ≤ a * b :=
  (pair_len f g).trans (mul_le_mul hf hg (Cube.len_nonneg _) ((Cube.len_nonneg _).trans hf))

omit [AddCommGroup V] in
theorem tag_classes {p q r s t : H → V} (hp : len (values p) ≤ K)
    (hq : len (values q) ≤ K) (hr : len (values r) ≤ K)
    (hs : len (values s) ≤ K) (ht : len (values t) ≤ K) :
    ∃ a : H → H, len (values a) ≤ K^5 ∧
      ∀ x, p (a x) = p x ∧ q (a x) = q x ∧ r (a x) = r x ∧
        s (a x) = s x ∧ t (a x) = t x := by
  obtain ⟨a,ha,h⟩ := representatives (fun x => (p x,q x,r x,s x,t x))
  refine ⟨a,h.trans ((pair_cost hp (pair_cost hq (pair_cost hr (pair_cost hs ht)))).trans_eq
    (by ring)),?_⟩
  intro x
  simpa only [Prod.mk.injEq] using ha x

def diff (r : H → H) {G : Type} [AddCommGroup G] (f : H → G) (x : H) := f x - f (r x)

lemma ev_sub (P : Fin d → V) (a b : Vec d) : ev P (a-b) = ev P a - ev P b := by
  simp only [ev,Pi.sub_apply,sub_smul,sum_sub_distrib]

omit [AddCommGroup H] [Fintype H] in
lemma diff_small {f : H → Vec d} (hf : ∀ x, Small (2^n) (f x)) (hn : 2 ≤ n)
    (r : H → H) (x : H) : Small (radius n) (diff r f x) := by
  intro i
  exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (hf x i) (hf (r x) i)).trans
    (radius_bound hn))

omit [AddCommGroup H] [Fintype H] in
lemma diff_eq {X : H → V} {U : Fin d → V} {b : H → Vec d} {t : H → V}
    (h : ∀ x, X x = ev U (b x) + t x) {r : H → H}
    (ht : ∀ x, t (r x) = t x) (x : H) : diff r X x = ev U (diff r b x) := by
  rw [diff,diff,ev_sub,h,h,ht,add_sub_add_right_eq_sub]

omit [AddCommGroup H] [Fintype H] in
lemma diff_mem {X : H → V} (h : ∀ x, X x ∈ A) (r : H → H) (x : H) :
    diff r X x ∈ A-A := sub_mem_sub (h _) (h _)

omit [AddCommGroup H] [Fintype H] in
lemma diff_row {X Y Z I : H → V} {r : H → H}
    (h : ∀ x, (X+Y-Z-I) (r x) = (X+Y-Z-I) x) (x : H) :
    diff r X x + diff r Y x - diff r Z x = diff r I x := by
  have he := h x
  simp only [Pi.sub_apply,Pi.add_apply] at he
  rw [← sub_eq_zero]
  unfold diff
  rw [show X x - X (r x) + (Y x - Y (r x)) - (Z x - Z (r x)) - (I x - I (r x)) =
    (X x + Y x - Z x - I x) - (X (r x) + Y (r x) - Z (r x) - I (r x)) by abel,
    he,sub_self]

lemma doubling {f : H → Vec d} (hf : len (defects f) ≤ K) :
    len (values f + values f) ≤ len (values f) * K := by
  have h : values f + values f ⊆ values f + defects f := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨a,rfl⟩ := of_value hx
    obtain ⟨b,rfl⟩ := of_value hy
    have hm := add_mem_add (Cube.value_mem f (a+b)) (Cube.defect_mem f a b)
    rw [Cube.defect,add_sub_cancel] at hm
    exact hm
  exact (Cube.len_mono h).trans ((Cube.len_add _ _).trans
    (mul_le_mul_of_nonneg_left hf (Cube.len_nonneg _)))

#print axioms tag_classes
#print axioms doubling

end Common
end Cyclic.Network
end
