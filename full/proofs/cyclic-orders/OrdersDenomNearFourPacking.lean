import OrdersDenomNearFourRank

/-! Code a projected lattice point by its actual readout and the cells
of a rounded representative. The cell count is bounded by the entropy
estimate for the intermediate frame, even when that frame is superlinear. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Anchor
open Finset
open scoped Classical Pointwise
set_option autoImplicit false

variable {n d m p : ℕ} {S : Finset (Z d)} {u : Fin m → Z d}

def cell (p : ℕ) (z : Z m) : Z m := fun i => z i / (p:ℤ)

lemma cell_mem {z : Z m} (hp : 1 ≤ p) (hz : ∀ i, (z i).natAbs ≤ p+1+m*p) :
    cell p z ∈ box m (m+2) := by
  apply mem_box.mpr
  intro i
  have he : (z i).natAbs ≤ (m+2)*p := (hz i).trans (by rw [add_mul,two_mul]; omega)
  have hp' : 0 < (p:ℤ) := Int.natCast_pos.mpr hp
  have hu : z i ≤ ((m+2:ℕ):ℤ)*p := by rw [← Int.natCast_mul]; omega
  have hl : -((m+2:ℕ):ℤ)*p ≤ z i := by rw [neg_mul,← Int.natCast_mul]; omega
  have h₁ := Int.ediv_le_of_le_mul hp' hu
  have h₂ := (Int.le_ediv_iff_mul_le hp').mpr hl
  unfold cell
  omega

lemma cell_close {z w : Z m} (hp : 1 ≤ p) (he : cell p z = cell p w) (i : Fin m) :
    ((z-w) i).natAbs ≤ p := by
  have hp' : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hh : z i / (p:ℤ) = w i / p := congrFun he i
  have hz := Int.emod_add_mul_ediv (z i) (p:ℤ)
  rw [hh] at hz
  have hw := Int.emod_add_mul_ediv (w i) (p:ℤ)
  have h₁ := Int.emod_lt (z i) hp'
  have h₂ := Int.emod_lt (w i) hp'
  have h₃ := Int.emod_nonneg (z i) hp'
  have h₄ := Int.emod_nonneg (w i) hp'
  rw [Pi.sub_apply]
  omega

lemma box_size (hn : 2 ≤ n) (hm : m ≤ 16*n^2) :
    cut n + 1 + m*cut n ≤ 2^(65*n) := by
  have h : m+2 ≤ 2^(5*n) := by
    have ht : 2 ≤ 2^(4*n) := le_self_pow₀ (by decide) (by omega)
    have hu := msize hn hm
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 4*n+1 ≤ 5*n by omega))
    rw [pow_succ]; omega
  have hc : 1 ≤ cut n := Nat.one_le_two_pow
  refine le_trans (show cut n+1+m*cut n ≤ (m+2)*cut n by rw [add_mul,two_mul]; omega) ?_
  exact (Nat.mul_le_mul_right (cut n) h).trans_eq (by rw [cut,← pow_add]; congr 1;omega)

lemma read_small (hn : 2 ≤ n) (h : Frame n S u) {z : Z m}
    (hz : ∀ i, (z i).natAbs ≤ cut n+1+m*cut n) : read u z ∈ box d (2^(70*n)) := by
  apply mem_box.mpr
  intro i
  refine (read_bound h.bound hz i).trans ?_
  refine (Nat.mul_le_mul (Nat.mul_le_mul (msize hn h.size) (box_size hn h.size))
    (le_refl (2^n))).trans_eq ?_
  rw [← pow_add,← pow_add]
  congr 1
  omega

lemma card_small_box (hn : 2 ≤ n) (hd : d ≤ n) :
    (box d (2^(70*n))).card ≤ 2^(71*n^2) := by
  rw [card_box]
  have hside : 2*2^(70*n)+1 ≤ 2^(71*n) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 70*n+2 ≤ 71*n by omega))
    rw [pow_add]
    have : 1 ≤ 2^(70*n) := Nat.one_le_two_pow
    norm_num
    omega
  refine (Nat.pow_le_pow_left hside d).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [sq,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hd

theorem packing (hn : 2 ≤ n) (hd : d ≤ n) (h : Frame n S u)
    {I : Type} [Fintype I] (f : I → E u (cut n)) (hf : Function.Injective f)
    (hm : ∀ i, f i ∈ lattice u (cut n)) (hb : ∀ i, ‖f i‖ ≤ cut n) :
    Fintype.card I ≤ 2^(141*n^2) := by
  choose z hz hw using fun i => lift_small (hm i) (hb i)
  let key := fun i => (cell (cut n) (z i),read u (z i))
  have hkey : Function.Injective key := by
    intro i j he
    have hc : cell (cut n) (z i) = cell (cut n) (z j) := congrArg Prod.fst he
    have hr : read u (z i) = read u (z j) := congrArg Prod.snd he
    have ht : read u (z i-z j) = 0 := by rw [map_sub,hr,sub_self]
    have heq := kill (p := cut n) ht (cell_close Nat.one_le_two_pow hc)
    apply hf
    rwa [map_sub,hz,hz,sub_eq_zero] at heq
  have hs : univ.image key ⊆ (box m (m+2)) ×ˢ (box d (2^(70*n))) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨cell_mem Nat.one_le_two_pow (hw i),read_small hn h (hw i)⟩
  have ht := card_le_card hs
  rw [card_image_of_injective _ hkey,card_univ,card_product,card_box m] at ht
  exact ht.trans ((Nat.mul_le_mul h.cells (card_small_box hn hd)).trans_eq
    (by rw [← pow_add]; congr 1; ring))

#print axioms packing
end Cyclic.Orders.NearFour.Anchor
end
