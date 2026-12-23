import OrdersDenomNearFourCoords

/-! Lift each weighted digit axis to an integral preimage, then expand
its signed coefficients on the original frame into actual differences. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Anchor
open Finset
open scoped Classical Pointwise
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] {n m d r C : ℕ} {u : Fin m → Z d}
  {S : Finset (Z d)}

def WordAt [DecidableEq V] (S : Finset V) (L : ℕ) (w : V) :=
  ∃ m ≤ L, ∃ f : Fin m → V, (∀ j, f j ∈ S-S) ∧ w = ∑ j, f j

lemma expand [DecidableEq V] {S : Finset V} {a : Fin m → V} (ha : ∀ i, a i ∈ S-S) (z : Z m) :
    WordAt S (∑ i, (z i).natAbs) (read a z) := by
  let I := Σ i, Fin (z i).natAbs
  let e := (Fintype.equivFin I).symm
  let f (i : Fin m) := if 0 ≤ z i then a i else -a i
  refine ⟨Fintype.card I,by simp only [I,Fintype.card_sigma,Fintype.card_fin,le_refl],
    fun j => f (e j).1,?_,?_⟩
  · intro j
    let i := (e j).1
    change f i ∈ S-S
    unfold f
    split
    · exact ha i
    obtain ⟨x,hx,y,hy,he⟩ := mem_sub.mp (ha i)
    rw [← he,neg_sub]
    exact sub_mem_sub hy hx
  rw [read_apply,e.sum_comp (fun i : I => f i.1),Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  change z i • a i = ∑ _ : Fin (z i).natAbs, f i
  rw [sum_const,card_univ,Fintype.card_fin,← natCast_zsmul,Int.natCast_natAbs]
  by_cases hi : 0 ≤ z i
  · rw [abs_of_nonneg hi,show f i = a i by exact if_pos hi]
  rw [abs_of_neg (lt_of_not_ge hi),show f i = -a i by exact if_neg hi,neg_smul,smul_neg,neg_neg]

lemma expand_bound (hn : 2 ≤ n) (hm : m ≤ 16*n^2)
    {z : Z m} (hz : ∀ i, (z i).natAbs ≤ 2^((C+23)*n)+1+m*cut n) :
    ∑ i, (z i).natAbs ≤ 2^((C+70)*n) := by
  have h₁ : 2^((C+23)*n) ≤ 2^((C+65)*n) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have h₂ : 1+m*cut n ≤ 2^((C+65)*n) := by
    refine le_trans ?_ ((box_size hn hm).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_add_left 65 C))))
    omega
  have h (i) (_ : i ∈ univ) : (z i).natAbs ≤ 2^((C+65)*n+1) := by
    rw [pow_succ]
    have := hz i
    omega
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (msize hn hm)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [Nat.add_mul]
  omega

lemma column_norm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : X}
    {W a : ℕ} (hw : (W:ℝ)*‖v‖ ≤ (2:ℝ)^(23*n)) (ha : a ≤ 2^(C*n)*W) :
    ‖(a:ℤ) • v‖ ≤ ((2^((C+23)*n):ℕ):ℝ) := by
  rw [natCast_zsmul,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_pow,Nat.cast_ofNat,Nat.add_mul,pow_add]
  have ht : (a:ℝ) ≤ 2^(C*n)*(W:ℝ) := by exact_mod_cast ha
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw (by positivity))

lemma lift_word (hn : 2 ≤ n) (h : Frame n (S-S) u)
    {x : E u (cut n)} (hx : x ∈ lattice u (cut n)) (R : ℕ) (hR : R ≤ 2^((C+23)*n))
    (hxs : ‖x‖ ≤ (R:ℝ)) :
    ∃ z : Z m, project u (cut n) z = x ∧ WordAt S (2^((C+70)*n)) (read u z) := by
  obtain ⟨z,hz,hb⟩ := lift_small hx hxs
  obtain ⟨l,hl,hf⟩ := expand (S := S) h.mem z
  have hlen := expand_bound (C := C) (z := z) hn h.size (fun i => (hb i).trans
    (Nat.add_le_add_right (Nat.add_le_add_right hR _) _))
  exact ⟨z,hz,l,hl.trans hlen,hf⟩

lemma lift_column (hn : 2 ≤ n) (h : Frame n (S-S) u)
    {v : E u (cut n)} (hv : v ∈ lattice u (cut n))
    {W a : ℕ} (hw : (W:ℝ)*‖v‖ ≤ (2:ℝ)^(23*n)) (ha : a ≤ 2^(C*n)*W) :
    ∃ z : Z m, project u (cut n) z = (a:ℤ) • v ∧
      WordAt S (2^((C+70)*n)) (read u z) := by
  have hh : (a:ℤ) • v ∈ lattice u (cut n) := Submodule.smul_mem _ (a:ℤ) hv
  have hs := column_norm (v := v) (C := C) (n := n) (W := W) (a := a) hw ha
  exact lift_word (C := C) hn h hh _ le_rfl hs

lemma eval_axis (β : Fin r → V) (i : Fin r) (a : ℤ) :
    read β (Pi.single i a) = a • β i := by
  simp [read_apply,Pi.single_apply,ite_smul]

lemma reassemble {p s : ℕ} {β : Fin r → E u p} {i : Fin s → Fin r} {a : Fin s → ℕ}
    {v : Fin s → Z m} (hv : ∀ j, project u p (v j) = (a j:ℤ) • β (i j))
    {z : Z m} {c : Z r} {w : Z s} (he : project u p z = ∑ l, c l • β l)
    (hc : c = ∑ j, w j • (Pi.single (i j) (a j : ℤ) : Z r)) :
    read u z = ∑ j, w j • read u (v j) := by
  have ht : project u p z = project u p (∑ j, w j • v j) := by
    rw [he,← read_apply,hc,map_sum,map_sum]
    exact sum_congr rfl fun j _ => by rw [map_zsmul,map_zsmul,hv,eval_axis]
  rw [read_equal ht,map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_zsmul]

#print axioms lift_column
#print axioms reassemble
end Cyclic.Orders.NearFour.Anchor
end
