import OrdersMomentsExactFourCells

/-! The large residue class spans the entire rational annihilator once
the test box is large enough. Its radix charge is bounded independently
of the auxiliary box size. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

variable {p d b M N L : ℕ}

lemma cell_size {r s x y z B : ℕ} (hm : 1 ≤ M) (hb : 1 ≤ B)
    (h : r+s ≤ d) (hx : B^d ≤ (M*B)^r * x) (hy : x ≤ z*y) :
    B^s ≤ M^d * z * y := by
  apply le_of_mul_le_mul_left _ (Nat.pow_pos (n := r) (by omega : 0 < B))
  rw [← pow_add]
  calc
    _ ≤ B^d := Nat.pow_le_pow_right hb h
    _ ≤ _ := hx.trans (Nat.mul_le_mul_left _ hy)
    _ = B^r * (M^r*z*y) := by rw [mul_pow];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right hm (by omega))))

lemma compare {s j t : ℕ} (hb : 1 < b) (h : s ≤ d) (hj : j ≤ s)
    (hN : L+d < N) (hc : b^(N*s) * b^t ≤ b^L * b^((N+1)*j)) :
    j = s ∧ t ≤ L+d := by
  rw [← pow_add,← pow_add,Nat.pow_le_pow_iff_right hb,Nat.succ_mul] at hc
  have he : j = s := by
    by_contra hne
    have hl := Nat.mul_le_mul_left N (show j+1 ≤ s by omega)
    rw [Nat.mul_succ] at hl
    omega
  subst j
  exact ⟨rfl,by omega⟩

lemma box_id (d B : ℕ) : ∃ f : (Fin d → Fin B) → Z d, Function.Injective f ∧
    ∀ x y i, (f x i - f y i).natAbs < B := by
  refine ⟨fun x i => (x i).val,?_,?_⟩
  · intro x y h
    exact funext fun i => Fin.ext (Int.ofNat_inj.mp (congrFun h i))
  · intro x y i
    have hx := (x i).isLt
    have hy := (y i).isLt
    dsimp
    omega

theorem annihilator [NeZero p] {U : Fin d → ZMod p} {S : Finset (ZMod p)}
    (hb : 1 < b) (hm : 1 ≤ M) (hM : 16*d ≤ M)
    (hl : M^d*(polar S).card ≤ b^L)
    (P : Marker b (evalQ (rows U S)).ker (ZMod p)) :
    ∃ T, T.card ≤ L+d ∧ (evalQ (rows U S)).ker ≤ P.space T := by
  let N := L+d+1
  let B := b^N
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have : NeZero B := ⟨by omega⟩
  obtain ⟨f,hi,hf⟩ := box_id d B
  obtain ⟨s,hs,hc,q,he⟩ := restrict_cell (show 0 < M*B by positivity) U S f
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  have : Nonempty ↥s := hs.to_subtype
  obtain ⟨t,ht,htc,htest⟩ := freq_cell (Nat.mul_le_mul_right B hM)
    (show 0 < M*B by positivity) (f := fun i : ↥s => f i) (fun x y => hf x y) he
  rw [Fintype.card_coe] at htc
  have : Nonempty ↥t := ht.to_subtype
  let g : ↥t → Z d := fun i => f i.val
  have hgi : Function.Injective g :=
    fun _ _ h => Subtype.ext (Subtype.ext (hi h))
  have hsmall : Small b N g := fun x y => hf _ _
  have hle : hull g ≤ (evalQ (rows U S)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change evalQ (rows U S) (rat d (g x-g y)) = 0
    rw [eval_cast]
    have hzero : test (rows U S) (g x-g y) = 0 := htest _ x.2 _ y.2
    rw [hzero,map_zero]
  obtain ⟨T,hT,hcost⟩ := P.pack (by omega) hgi hsmall hle
  rw [Fintype.card_coe] at hcost
  have h₁ := (cell_size hm hB (test_rank (rows U S)) hc htc).trans (Nat.mul_le_mul_right _ hl)
  unfold B at h₁
  rw [← pow_mul] at h₁
  have h₂ : b^(N*finrank ℚ (evalQ (rows U S)).ker) * b^T.card ≤ b^L * b^((N+1)*finrank ℚ (hull g)) := (Nat.mul_le_mul_right (b^T.card) h₁).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hcost)
  obtain ⟨hr,hl'⟩ := compare (N := N) (L := L) hb (by simpa [Q] using (evalQ (rows U S)).ker.finrank_le)
    (Submodule.finrank_mono hle) (by unfold N;omega) h₂
  exact ⟨T,hl', (Submodule.eq_of_le_of_finrank_eq hle hr).ge.trans hT⟩

#print axioms annihilator
end Saturate
end Cyclic.Orders.NearFour.Exact
end
