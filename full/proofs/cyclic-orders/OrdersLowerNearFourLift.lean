import OrdersLowerNearFourTiles

/-! A base and all k steps chosen independently in the first J blocks
stay in the first (k+1)J blocks under every vertex sum. Reading residues
therefore commutes with every vertex and preserves every exact cube. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Tile
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {N M J b k : ℕ} [NeZero N]

def liftCube (M : ℕ) (v : Params k (Index b J)) (c : Params k (Power b N)) :
    Params k (Power b M) :=
  (fun i => block M (v.1 i) (c.1 i),block M v.2 c.2)

lemma lift_inj (h : N*J ≤ M) :
    Function.Injective (fun z : Params k (Index b J) × Params k (Power b N) =>
      liftCube M z.1 z.2) := by
  rintro ⟨v,c⟩ ⟨w,d⟩ he
  have hb : v.2 = w.2 ∧ c.2 = d.2 := block_inj h (congrArg Prod.snd he)
  have hs (i) : v.1 i = w.1 i ∧ c.1 i = d.1 i :=
    block_inj h (congrFun (congrArg Prod.fst he) i)
  exact Prod.ext (Prod.ext (funext fun i => (hs i).1) hb.1)
    (Prod.ext (funext fun i => (hs i).2) hb.2)

omit [NeZero N] in
lemma short_le (h : N*((k+1)*J) ≤ M) : N*J ≤ M := by
  rw [Nat.succ_mul,mul_add] at h
  omega

lemma val_slot (h : N*((k+1)*J) ≤ M) (v : Params k (Index b J)) (c : Params k (Power b N))
    (w : Word k) (j : Fin b) :
    (slot w (liftCube M v c) j).val =
      (block M v.2 c.2 j).val + ∑ i ∈ w, (block M (v.1 i) (c.1 i) j).val ∧
    (slot w (liftCube M v c) j).val < N*((k+1)*J) := by
  let x := block M v.2 c.2 j
  let y := fun i => block M (v.1 i) (c.1 i) j
  have ha := short_le h
  have hx : x.val < N*J := block_region ha v.2 c.2 j
  have hy (i) : (y i).val ≤ N*J := (block_region ha (v.1 i) (c.1 i) j).le
  have hw : w.card ≤ k := (card_le_univ w).trans_eq (Fintype.card_fin k)
  have hb : (∑ i ∈ w, (y i).val) ≤ k*(N*J) :=
    (sum_le_sum (s := w) (fun i _ => hy i)).trans (by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hw)
  have ht : x.val + ∑ i ∈ w, (y i).val < N*((k+1)*J) := by
    rw [show N*((k+1)*J) = N*J+k*(N*J) by ring]
    exact Nat.add_lt_add_of_lt_of_le hx hb
  have he : slot w (liftCube M v c) j = ((x.val + ∑ i ∈ w, (y i).val : ℕ) : ZMod M) := by
    have hM : NeZero M := ⟨((Nat.zero_le _).trans_lt (ht.trans_le h)).ne'⟩
    simp only [slot,Gowers.vertex,liftCube,Pi.add_apply,Finset.sum_apply,Nat.cast_add,
      Nat.cast_sum,ZMod.natCast_zmod_val,x,y]
  rw [he,ZMod.val_natCast_of_lt (ht.trans_le h)]
  exact ⟨rfl,ht⟩

lemma read_slot (h : N*((k+1)*J) ≤ M) (v : Params k (Index b J))
    (c : Params k (Power b N)) (w : Word k) :
    read N (slot w (liftCube M v c)) = slot w c := by
  funext j
  rw [read,(val_slot h v c w j).1]
  simp only [Nat.cast_add,Nat.cast_sum,slot,Gowers.vertex,
    Pi.add_apply,Finset.sum_apply,block_val (short_le h),Nat.cast_mul,ZMod.natCast_self,zero_mul,
    add_zero,ZMod.natCast_zmod_val]

variable [NeZero M]

theorem lift_count (h : N*((k+1)*J) ≤ M) (A : Power b N → Prop) (q : Power b N → ℝ) :
    Fintype.card (Params k (Index b J)) * (univ.filter (exactCube (d := k) A q)).card ≤
      (univ.filter (exactCube (d := k) (liftSet M ((k+1)*J) A) (q ∘ read N))).card := by
  rw [← card_univ,← card_product]
  refine card_le_card_of_injOn _ ?_ (lift_inj (short_le h)).injOn
  rintro ⟨v,c⟩ hc
  obtain ⟨ha,hq⟩ := (mem_filter.mp (mem_product.mp hc).2).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro w
    refine ⟨fun j => (val_slot h v c w j).2,?_⟩
    rw [read_slot h]
    exact ha w
  simpa only [Function.comp_apply,read_slot h] using hq

#print axioms lift_count
end Cyclic.Orders.NearFour.Tile
end
