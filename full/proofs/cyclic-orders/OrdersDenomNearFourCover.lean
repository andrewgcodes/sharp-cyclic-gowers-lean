import OrdersDenomNearFourCount
import NetworkDilationAtoms

/-! Cover the given image by translates of prescribed differences.
The translate alphabet is small, hence the resulting difference map
still has a small joint defect alphabet. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Anchor
open Finset Network.Dilation
open scoped Classical Pointwise
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] {n d : ℕ}

lemma cover [DecidableEq V] {T : H → V} (h : Regular n T) {S : Finset V} (hs : S ⊆ Cube.values T)
    (hd : (Cube.values T).card ≤ 2^n*S.card) :
    ∃ t : H → V, (Cube.values t).card ≤ 2^(2*n) ∧ ∀ x, T x-t x ∈ S-S := by
  let E := Cube.values T
  let F := Cube.values (defect T)
  have hplus : E+S ⊆ E+F := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨i,rfl⟩ := exists_value ha
    obtain ⟨j,rfl⟩ := exists_value (hs hb)
    exact mem_add.mpr ⟨_,Cube.value_mem T (i+j),_,Cube.value_mem (defect T) (i,j),
      by dsimp [defect]; abel⟩
  have hcard : (E+S).card ≤ 2^(2*n)*S.card := by
    refine (card_le_card hplus).trans (card_add_le.trans ((Nat.mul_le_mul hd h).trans_eq ?_))
    rw [two_mul,pow_add]
    ring
  have hne : S.Nonempty := by
    have he : (Cube.values T).Nonempty := ⟨T 0,Cube.value_mem T 0⟩
    exact card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr he).trans_le hd))
  obtain ⟨U,_,hu,hcov⟩ := ruzsa_covering_add hne
    (show ((E+S).card:ℝ) ≤ 2^(2*n)*(S.card:ℝ) by exact_mod_cast hcard)
  have ht (x : H) : ∃ y ∈ U, T x-y ∈ S-S := by
    obtain ⟨y,hy,z,hz,he⟩ := mem_add.mp (hcov (Cube.value_mem T x))
    exact ⟨y,hy,by rwa [← he,add_sub_cancel_left]⟩
  choose t ht he using ht
  exact ⟨t,(card_values t U ht).trans (by exact_mod_cast hu),he⟩

lemma cover_regular {T t : H → V} (h : Regular n T) (ht : (Cube.values t).card ≤ 2^(2*n)) :
    Regular (7*n) (fun x => T x-t x) := by
  let F := Cube.values t
  have he (x : H × H) : defect (fun x => T x-t x) x ∈ Cube.values (defect T) - (F+F-F) := by
    have ht' : defect t x ∈ F+F-F :=
      sub_mem_sub (add_mem_add (Cube.value_mem t x.1) (Cube.value_mem t x.2))
        (Cube.value_mem t (x.1+x.2))
    have h₁ : defect (fun x => T x-t x) x = defect T x - defect t x := by
      dsimp [defect]; abel
    rw [h₁]
    exact sub_mem_sub (Cube.value_mem _ _) ht'
  refine (card_values _ _ he).trans (card_sub_le.trans ?_)
  refine (Nat.mul_le_mul h (card_sub_le.trans
    (Nat.mul_le_mul (card_add_le.trans (Nat.mul_le_mul ht ht)) ht))).trans_eq ?_
  rw [← pow_add,← pow_add,← pow_add]
  congr 1
  omega

omit [AddCommGroup H] in
lemma diff_bound {T : H → Z d} (h : ∀ x i, (T x i).natAbs ≤ 2^n)
    {S : Finset (Z d)} (hs : S ⊆ Cube.values T) (hn : 1 ≤ n) :
    ∀ x ∈ S-S, ∀ i, (x i).natAbs ≤ 2^(7*n) := by
  intro x hx i
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  obtain ⟨x,rfl⟩ := exists_value (hs ha)
  obtain ⟨y,rfl⟩ := exists_value (hs hb)
  rw [Pi.sub_apply]
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (h x i) (h y i)).trans ?_)
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms cover
#print axioms cover_regular
end Cyclic.Orders.NearFour.Anchor
end
