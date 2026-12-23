import OrdersDenomNearFourDefs

/-! An intermediate frame can be longer than the final list. Its entropy
bound controls the number of cells in the later rounding argument. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Anchor
open Finset
open scoped Classical Pointwise
set_option autoImplicit false

abbrev Z (r : ℕ) := Fin r → ℤ
variable {n d m s : ℕ} {V : Type} [AddCommGroup V]

def read (u : Fin m → V) := Fintype.linearCombination ℤ u

lemma read_apply (u : Fin m → V) (z : Z m) : read u z = ∑ i, z i • u i :=
  Fintype.linearCombination_apply _ _ _

lemma read_bound {u : Fin m → Z d} {z : Z m} {b a : ℕ}
    (hu : ∀ j i, (u j i).natAbs ≤ b) (hz : ∀ i, (z i).natAbs ≤ a) (i : Fin d) :
    (read u z i).natAbs ≤ m*a*b := by
  rw [read_apply,Finset.sum_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have h (j : Fin m) (_ : j ∈ univ) : ((z j • u j) i).natAbs ≤ a*b := by
    rw [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul (hz j) (hu j i)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_assoc] using sum_le_sum h

def box (m b : ℕ) : Finset (Z m) :=
  Fintype.piFinset (fun _ => Icc (-(b:ℤ)) (b:ℤ))

lemma mem_box {z : Z m} {b : ℕ} : z ∈ box m b ↔ ∀ i, (z i).natAbs ≤ b := by
  simp only [box,Fintype.mem_piFinset,mem_Icc]
  exact forall_congr' fun i => by omega

lemma card_box (m b : ℕ) : (box m b).card = (2*b+1)^m := by
  simp only [box,Fintype.card_piFinset,Int.card_Icc,prod_const,card_univ,Fintype.card_fin]
  congr 1
  omega

lemma msize (hn : 2 ≤ n) (hm : m ≤ 16*n^2) : m ≤ 2^(4*n) := by
  calc
    m ≤ 16*n^2 := hm
    _ ≤ 2^4*(2^n)^2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

def input (s : ℕ) (z : Fin m → Fin (s+1)) : Z m := fun i => (z i).val

lemma input_small (z : Fin m → Fin (s+1)) (i : Fin m) :
    (input s z i).natAbs ≤ s := by
  simp only [input,Int.natAbs_natCast]
  exact Nat.le_of_lt_succ (z i).isLt

def Free (s : ℕ) (u : Fin m → V) : Prop :=
  Function.Injective (fun z : Fin m → Fin (s+1) => read u (input s z))

lemma free_count (hn : 2 ≤ n) (hd : d ≤ n) (hm : m ≤ 16*n^2) (hs : s ≤ 2^n)
    {u : Fin m → Z d} (hu : ∀ j i, (u j i).natAbs ≤ 2^n) (hf : Free s u) :
    (s+1)^m ≤ 2^(7*n^2) := by
  have hsub : univ.image (fun z : Fin m → Fin (s+1) => read u (input s z)) ⊆
      box d (2^(6*n)) := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    apply mem_box.mpr
    intro i
    refine (read_bound hu (input_small z) i).trans ?_
    refine (Nat.mul_le_mul (Nat.mul_le_mul (msize hn hm) hs) (le_refl (2^n))).trans_eq ?_
    rw [← pow_add,← pow_add,show 4*n+n+n = 6*n by omega]
  have h := card_le_card hsub
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,card_box] at h
  have hside : 2*2^(6*n)+1 ≤ 2^(7*n) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 6*n+2 ≤ 7*n by omega))
    rw [pow_add]
    have : 1 ≤ 2^(6*n) := Nat.one_le_two_pow
    norm_num
    omega
  refine h.trans ((Nat.pow_le_pow_left hside d).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [sq,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hd

lemma factorial_le (n : ℕ) : n.sqrt.factorial ≤ 2^n := by
  refine (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.sqrt_le _)

lemma sqrt_large (hn : 2 ≤ n) : 2 ≤ n.sqrt + 1 := by
  have hs := Nat.lt_succ_sqrt n
  by_contra! h
  have : n.sqrt = 0 := by omega
  rw [this] at hs
  omega

lemma cell_count (hn : 2 ≤ n) (hm : m ≤ 16*n^2) (hc : (n.sqrt+1)^m ≤ 2^(7*n^2)) :
    (2*(m+2)+1)^m ≤ 2^(70*n^2) := by
  have hb := sqrt_large hn
  have hs : 2*(m+2)+1 ≤ (n.sqrt + 1)^10 := by
    have hw : n ≤ (n.sqrt+1)^2 := by rw [sq]; exact (Nat.lt_succ_sqrt n).le
    have hv : n^2 ≤ (n.sqrt+1)^4 := by
      rw [show 4=2*2 by rfl,pow_mul]
      exact Nat.pow_le_pow_left hw _
    have hc' : 64 ≤ (n.sqrt+1)^6 := Nat.pow_le_pow_left hb 6
    rw [show 10=6+4 by rfl,pow_add]
    refine le_trans ?_ (Nat.mul_le_mul hc' hv)
    have : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
    omega
  refine (Nat.pow_le_pow_left hs m).trans ?_
  rw [← pow_mul,Nat.mul_comm 10 m,pow_mul]
  exact (Nat.pow_le_pow_left hc 10).trans_eq (by rw [← pow_mul]; congr 1; ring)

#print axioms free_count
#print axioms cell_count
end Cyclic.Orders.NearFour.Anchor
end
