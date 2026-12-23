import OrdersMomentsExactFourDefs
import OrdersDropNearFourRank
import OrdersShortNearFourCount

/-! A radix packing lemma. We count residues in the *image lattice*,
so the number of colors uses its rank, not its ambient dimension. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

abbrev Z (d : ℕ) := Fin d → ℤ
abbrev Q (d : ℕ) := Fin d → ℚ
variable {d b N : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

lemma large_class [Nonempty Y] (f : X → Y) :
    ∃ y, Fintype.card X ≤ Fintype.card Y * Fintype.card {x // f x = y} := by
  obtain ⟨y,_,hy⟩ := univ.exists_max_image (fun y => Fintype.card {x // f x = y})
    univ_nonempty
  refine ⟨y,?_⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
  exact (sum_le_sum (s := univ) fun z _ => hy z (mem_univ z)).trans_eq
    (by rw [sum_const,card_univ,smul_eq_mul])

def rat (d : ℕ) := Extract.rational (Fin d)

lemma rat_apply (z : Z d) (i : Fin d) : rat d z i = (z i:ℚ) := rfl

def hull (f : X → Z d) : Submodule ℚ (Q d) :=
  Submodule.span ℚ (Set.range fun t : X × X => rat d (f t.1 - f t.2))

omit [Fintype X] in
lemma hull_mem (f : X → Z d) (x y : X) : rat d (f x - f y) ∈ hull f :=
  Submodule.subset_span (Set.mem_range_self (x,y))

lemma rank_cast {A : Type} [Fintype A] (S : Set (A → ℤ)) (hS : S.Finite) :
    finrank ℤ (Submodule.span ℤ S) =
      finrank ℚ (Submodule.span ℚ (Extract.rational A '' S)) := by
  let P := Extract.rational A
  have : Module.Finite ℤ (Submodule.span ℤ (P '' S)) :=
    Module.Finite.span_of_finite ℤ (hS.image P)
  have h := (Submodule.equivMapOfInjective P Extract.rat_inj (Submodule.span ℤ S)).finrank_eq
  rw [Submodule.map_span,← Submodule.finrank_span_eq_finrank_span ℤ ℚ (P '' S)] at h
  exact h

lemma hull_rank (f : X → Z d) :
    finrank ℤ (Submodule.span ℤ (Set.range fun t : X × X => f t.1 - f t.2)) =
      finrank ℚ (hull f) := by
  rw [rank_cast _ (Set.finite_range _),← Set.range_comp]; rfl

omit [Fintype X] in
lemma residue {V : Type} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
    (hb : 0 < b) (f : X → V) :
    ∃ (t : X → Fin (finrank ℤ V) → Fin b) (q : X → V),
      ∀ x y, t x = t y → f x - f y = (b:ℤ) • (q x - q y) := by
  let e := (Module.finBasis ℤ V).equivFun
  let t := fun x i => (⟨(e (f x) i % b).toNat,by have := Int.emod_lt_of_pos (e (f x) i) (by omega : (0:ℤ) < b); omega⟩ : Fin b)
  let q := fun x => e.symm (fun i => e (f x) i / b)
  refine ⟨t,q,?_⟩
  intro x y h
  apply e.injective
  rw [map_smul,map_sub,map_sub]
  funext i
  simp only [q,LinearEquiv.apply_symm_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have he := congrArg Fin.val (congrFun h i)
  have hx := Int.emod_nonneg (e (f x) i) (by omega : (b:ℤ) ≠ 0)
  have hy := Int.emod_nonneg (e (f y) i) (by omega : (b:ℤ) ≠ 0)
  dsimp only [t] at he
  rw [mul_sub]
  have ha := Int.emod_add_mul_ediv (e (f x) i) b
  have hc := Int.emod_add_mul_ediv (e (f y) i) b
  omega

lemma fibers [Nonempty X] (hb : 0 < b) (f : X → Z d) :
    ∃ (t : X → Fin (finrank ℚ (hull f)) → Fin b) (q : X → Z d),
      ∀ x y, t x = t y → f x - f y = (b:ℤ) • (q x - q y) := by
  let L := Submodule.span ℤ (Set.range fun t : X × X => f t.1 - f t.2)
  let o := Classical.arbitrary X
  let z : X → L := fun x => ⟨f x - f o,Submodule.subset_span (Set.mem_range_self (x,o))⟩
  obtain ⟨t,q,ht⟩ := residue hb z
  rw [← hull_rank f]
  refine ⟨t,fun x => (q x).val,?_⟩
  intro x y h
  have he := congrArg L.subtype (ht x y h)
  rw [map_sub,map_smul,map_sub] at he
  change f x - f o - (f y - f o) = _ at he
  rwa [sub_sub_sub_cancel_right] at he

#print axioms fibers
end Saturate
end Cyclic.Orders.NearFour.Exact
end
