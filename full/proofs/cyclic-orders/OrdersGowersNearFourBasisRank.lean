import OrdersCoefficientsNearFourGridDefs
import OrdersReturnRegular

/-! Integerize the labels, preserving every indexed difference.
The horizontal injection converts the graph size back into ambient
probability without a density loss. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Frame
open Finset Module
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {p n d : ℕ} {I J V : Type} [Fintype I] [Nonempty I] [Fintype J]
  [AddCommGroup V] [Module ℚ V]

private lemma diff_count {G : Type} [AddCommGroup G] [DecidableEq G]
    (v : I → G) (φ : I × I → J)
    (h : ∀ a b c d, φ (a,b) = φ (c,d) → v a - v b = v c - v d) :
    (univ.image v - univ.image v).card ≤ Fintype.card J := by
  let g := Function.invFun φ
  let r (j : J) := v (g j).1 - v (g j).2
  have hs : univ.image v - univ.image v ⊆ univ.image r := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have he : φ (g (φ (i,j))) = φ (i,j) := Function.invFun_eq (Set.mem_range_self _)
    exact mem_image.mpr ⟨φ (i,j),mem_univ _,h _ _ i j he⟩
  exact ((card_le_card hs).trans card_image_le).trans_eq (card_univ)

theorem thin [NeZero p] (hn : 1 ≤ n) (u : I → ZMod p) (hi : Function.Injective u)
    (f : I → V) (φ : I × I → J) (hj : Fintype.card J ≤ 2^n * Fintype.card I)
    (hφ : ∀ a b c d, φ (a,b) = φ (c,d) → u a-u b = u c-u d ∧ f a-f b = f c-f d) :
    ∃ (S : I → Prop) (W : Submodule ℚ V), Module.Finite ℚ W ∧ finrank ℚ W ≤ 121*n ∧
      eps (121*n) ≤ Cube.pr S ∧ ∀ x, S x → f x ∈ W := by
  obtain ⟨e,w,L,hw,hd⟩ := Return.integerize f
  let v (x : I) := (u x,w x)
  have hv : Function.Injective v := fun _ _ h => hi (congrArg Prod.fst h)
  let A := univ.image v
  have ha : A.card = Fintype.card I := (card_image_of_injective _ hv).trans card_univ
  have hs : A.Nonempty := univ_nonempty.image _
  have hk : (2:ℝ) ≤ 2^n := le_self_pow₀ (by norm_num) (by omega)
  have hdiff : Cube.len (A-A) ≤ ((2:ℝ)^n)^1 * Cube.len A := by
    have hx : (A-A).card ≤ Fintype.card J := diff_count v φ (fun a b c d he =>
      Prod.ext (hφ a b c d he).1 (hd a b c d (hφ a b c d he).2))
    rw [pow_one,Cube.len,Cube.len,ha]
    exact_mod_cast hx.trans hj
  obtain ⟨T,hT,ht,hr⟩ := Coord.Rank.thin Coord.Rank.weakPFR 1 A hs hn hk le_rfl hdiff
  let S := fun x => v x ∈ T
  have ht' : T = (univ.filter S).image v := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (hT hx)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
    rintro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  let U := Submodule.span ℚ (Set.range (fun x : ↥T => Short.rat x.val.2))
  refine ⟨S,U.map L,inferInstance,(Submodule.finrank_map_le _ _).trans hr,?_,?_⟩
  · rw [Cube.le_pr,eps,one_div,inv_mul_eq_div,Counting.size]
    rw [Cube.len,ha,Cube.len,ht',card_image_of_injective _ hv,← pow_mul,Nat.mul_comm n] at ht
    have hc : (↑(univ.filter S).card : ℝ) = Counting.num S := by
      unfold Counting.num
      congr 3
    rwa [hc] at ht
  intro x hx
  exact ⟨Short.rat (w x),Submodule.subset_span ⟨(⟨v x,hx⟩ : ↥T),rfl⟩,hw x⟩

#print axioms thin
end Cyclic.Orders.NearFour.Metric.Frame
end
