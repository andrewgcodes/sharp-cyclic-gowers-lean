import OrdersNearFourDefs
import OrdersControlDescend

/-! Transfer from an arbitrarily large modulus back to the original
one. The fundamental cell is partitioned into complete blocks and
the incomplete tail is excluded before using agreement. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Tile
open Finset Agreement
open scoped Classical BigOperators
set_option autoImplicit false
variable {N M J b k : ℕ}

abbrev Power (b N : ℕ) := Fin b → ZMod N
abbrev Index (b J : ℕ) := Fin b → Fin J

def read (N : ℕ) (y : Power b M) : Power b N := fun i => (y i).val

def offset (N M : ℕ) (w : Index b J) : Power b M := fun i => ↑(N * (w i).val)

def block (M : ℕ) (w : Index b J) (x : Power b N) : Power b M :=
  fun i => ↑((x i).val + N * (w i).val)

def region (N J : ℕ) (y : Power b M) := ∀ i, (y i).val < N*J

def liftSet (M J : ℕ) (A : Power b N → Prop) (y : Power b M) :=
  region N J y ∧ A (read N y)

variable [NeZero N]

lemma as_section (w : Index b J) (x : Power b N) :
    block M w x = Multi.sectionAt N (offset N M w) x := by
  funext i
  simp only [block,Multi.sectionAt,offset,Nat.cast_add]

lemma block_val (h : N*J ≤ M) (w : Index b J) (x : Power b N) (i : Fin b) :
    (block M w x i).val = (x i).val + N * (w i).val := by
  apply ZMod.val_natCast_of_lt
  have hh := Nat.mul_le_mul_left N (w i).isLt
  rw [Nat.mul_succ] at hh
  have := (x i).val_lt
  omega

lemma block_region (h : N*J ≤ M) (w : Index b J) (x : Power b N) :
    region N J (block M w x) := by
  intro i
  rw [block_val h]
  have hh := Nat.mul_le_mul_left N (w i).isLt
  rw [Nat.mul_succ] at hh
  have := (x i).val_lt
  omega

lemma read_block (h : N*J ≤ M) (w : Index b J) (x : Power b N) :
    read N (block M w x) = x := by
  funext i
  simp [read,block_val h]

lemma index_block (h : N*J ≤ M) (w : Index b J) (x : Power b N) (i : Fin b) :
    (block M w x i).val / N = (w i).val := by
  rw [block_val h,Nat.add_mul_div_left _ _ (NeZero.pos _),Nat.div_eq_of_lt (x i).val_lt,zero_add]

lemma block_inj (h : N*J ≤ M) {u v : Index b J} {x z : Power b N}
    (he : block M u x = block M v z) : u = v ∧ x = z := by
  refine ⟨funext fun i => Fin.ext ?_,?_⟩
  · rw [← index_block h u x i,he,index_block h]
  · rw [← read_block h u x,he,read_block h]

variable [NeZero M]

lemma blocks_cover (y : Power b M) (hy : region N J y) :
    ∃ w : Index b J, block M w (read N y) = y := by
  let w : Index b J := fun i => ⟨(y i).val / N,(Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr
    (by rw [Nat.mul_comm]; exact hy i)⟩
  refine ⟨w,?_⟩
  funext i
  simp only [block,read,w,ZMod.val_natCast,Nat.mod_add_div,ZMod.natCast_zmod_val]

lemma card_power (b : ℕ) : Fintype.card (Power b N) = N^b := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem best_block (hJ : 0 < J) (h : N*J ≤ M) (B : Power b M → Prop)
    (hb : ∀ y, B y → region N J y) :
    ∃ w : Index b J, Cube.pr B ≤ Cube.pr (fun x : Power b N => B (block M w x)) := by
  let _ : Nonempty (Index b J) := ⟨fun _ => ⟨0,hJ⟩⟩
  let T (w : Index b J) := univ.filter fun x : Power b N => B (block M w x)
  obtain ⟨w,_,hw⟩ := exists_max_image univ (fun i => (T i).card) univ_nonempty
  have hs : univ.filter B ⊆ univ.biUnion (fun i => (T i).image (block M i)) := by
    intro y hy
    have hh := (mem_filter.mp hy).2
    obtain ⟨i,hi⟩ := blocks_cover y (hb y hh)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨read N y,mem_filter.mpr ⟨mem_univ _,by rwa [hi]⟩,hi⟩⟩
  have hu : (univ.filter B).card ≤ J^b * (T w).card := by
    refine ((card_le_card hs).trans card_biUnion_le).trans ?_
    refine (sum_le_sum (g := fun _ => (T w).card)
      (fun i hi => card_image_le.trans (hw i hi))).trans ?_
    simp [Index]
  refine ⟨w,?_⟩
  rw [Cube.pr_num,Cube.pr_num,div_le_div_iff₀ (Counting.size_pos _) (Counting.size_pos _)]
  have hnat : (univ.filter B).card * Fintype.card (Power b N) ≤
      (T w).card * Fintype.card (Power b M) := by
    rw [card_power,card_power]
    apply (Nat.mul_le_mul_right _ hu).trans
    rw [mul_comm (J^b),mul_assoc,← mul_pow,Nat.mul_comm J N]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
  unfold Counting.num Counting.size
  exact_mod_cast hnat

#print axioms best_block
end Cyclic.Orders.NearFour.Tile
end
