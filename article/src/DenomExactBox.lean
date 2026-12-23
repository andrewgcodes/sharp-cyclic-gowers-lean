import DenomProjection

/-! Column-list conventions for Section 8.2 and the rational word metric. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Exact
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {a b c d e n : ℕ} {K : ℝ}


def ev (P : Fin d → V) (z : Fin d → ℤ) := ∑ j, z j • P j

def IBox (b : ℕ) (P : Fin d → V) (v : V) :=
  ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^b) ∧ v = ev P z

def RBox (b : ℕ) (P : Fin d → V) (v : V) :=
  ∃ (D : ℕ) (z : Fin d → ℤ), 0 < D ∧ D ≤ 2^b ∧
    (∀ j, (z j).natAbs ≤ 2^b) ∧ D • v = ev P z

variable {P : Fin d → V} {W : Fin e → V} {x y : V}

theorem ev_append (P : Fin d → V) (W : Fin e → V) (z : Fin d → ℤ) (w : Fin e → ℤ) :
    ev (Fin.append P W) (Fin.append z w) = ev P z + ev W w := by
  rw [ev, Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,ev]

theorem append_bound {z : Fin d → ℤ} {w : Fin e → ℤ} {m : ℕ}
    (hz : ∀ i, (z i).natAbs ≤ m) (hw : ∀ i, (w i).natAbs ≤ m) :
    ∀ i, (Fin.append z w i).natAbs ≤ m := by
  intro i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hz i
  | right i => rw [Fin.append_right]; exact hw i

theorem ev_scale (P : Fin d → V) (D : ℕ) (z : Fin d → ℤ) :
    D • ev P z = ev P (fun j => (D:ℤ) * z j) := by
  simp only [ev,Finset.smul_sum,mul_smul,natCast_zsmul]

theorem scale_bound {z : Fin d → ℤ} (hz : ∀ i, (z i).natAbs ≤ 2^b)
    {D : ℕ} (hd : D ≤ 2^a) (i : Fin d) :
    ((D:ℤ)*z i).natAbs ≤ 2^(a+b) := by
  rw [Int.natAbs_mul, Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul hd (hz i)

theorem IBox.zero (P : Fin d → V) (b : ℕ) : IBox b P 0 :=
  ⟨0,by simp,by simp [ev]⟩

theorem IBox.one (v : V) (b : ℕ) : IBox b (fun _ : Fin 1 => v) v :=
  ⟨fun _ => 1,fun _ => Nat.one_le_two_pow,by simp [ev]⟩

theorem IBox.mono (hx : IBox b P x) (h : b ≤ c) : IBox c P x := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨z,fun i => (hz i).trans (Nat.pow_le_pow_right (by decide) h),rfl⟩

theorem IBox.append (hx : IBox b P x) (hy : IBox b W y) :
    IBox b (Fin.append P W) (x+y) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  exact ⟨Fin.append z w,append_bound hz hw,(ev_append _ _ _ _).symm⟩

theorem IBox.right (P : Fin d → V) (hy : IBox b W y) : IBox b (Fin.append P W) y := by
  simpa only [zero_add] using (IBox.zero P b).append hy

theorem IBox.rational (hx : IBox b P x) : RBox b P x := by
  obtain ⟨z,hz,he⟩ := hx
  exact ⟨1,z,by decide,Nat.one_le_two_pow,hz,by rw [one_smul,he]⟩

theorem RBox.zero (P : Fin d → V) (b : ℕ) : RBox b P 0 := (IBox.zero P b).rational

theorem RBox.mono (hx : RBox b P x) (h : b ≤ c) : RBox c P x := by
  obtain ⟨D,z,hp,hd,hz,he⟩ := hx
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact ⟨D,z,hp,hd.trans hh,fun j => (hz j).trans hh,he⟩

theorem RBox.neg (hx : RBox b P x) : RBox b P (-x) := by
  obtain ⟨D,z,hp,hd,hz,he⟩ := hx
  exact ⟨D,fun i => -z i,hp,hd,fun i => by simpa only [Int.natAbs_neg] using hz i,
    by rw [smul_neg,he]; simp [ev]⟩

theorem RBox.add (hx : RBox a P x) (hy : RBox b P y) : RBox (a+b+1) P (x+y) := by
  obtain ⟨D,z,hp,hd,hz,he⟩ := hx
  obtain ⟨E,w,hr,hf,hw,hg⟩ := hy
  refine ⟨D*E,fun i => (E:ℤ)*z i+(D:ℤ)*w i, Nat.mul_pos hp hr,?_,?_,?_⟩
  · have h : D*E ≤ 2^(a+b) := by rw [pow_add]; exact Nat.mul_le_mul hd hf
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · intro i
    apply (Int.natAbs_add_le _ _).trans
    rw [pow_succ, mul_two]
    exact Nat.add_le_add ((scale_bound hz hf i).trans_eq (by rw [Nat.add_comm])) (scale_bound hw hd i)
  · rw [smul_add, mul_smul, mul_smul, smul_comm D E x, he, hg, ev_scale, ev_scale]
    simp only [ev,add_smul, Finset.sum_add_distrib]

theorem RBox.append (hx : RBox a P x) (hy : IBox b W y) :
    RBox (a+b) (Fin.append P W) (x+y) := by
  obtain ⟨D,z,hp,hd,hz,he⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right a b)
  exact ⟨D,Fin.append z (fun j => (D:ℤ)*w j),hp,hd.trans h,
    append_bound (fun i => (hz i).trans h) (scale_bound hw hd),
    by rw [ev_append,smul_add,he,ev_scale]⟩

theorem RBox.left (W : Fin e → V) (hx : RBox a P x) : RBox a (Fin.append P W) x := by
  simpa only [add_zero] using hx.append (IBox.zero W 0)

def words (b : ℕ) (P : Fin d → V) : Balls V where
  near t v := v = 0 ∨ ∃ m, m+1 ≤ (b+1)*t ∧ RBox m P v
  zero _ := Or.inl rfl
  inv := by
    rintro _ _ (rfl | ⟨m,hm,hv⟩)
    · exact Or.inl neg_zero
    · exact Or.inr ⟨m,hm,hv.neg⟩
  mono := by
    rintro s t v h (rfl | ⟨m,hm,hv⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨m,hm.trans (Nat.mul_le_mul_left _ h),hv⟩
  triangle := by
    rintro s t x y hx hy
    rw [Nat.mul_add]
    rcases hx with rfl | ⟨i,hi,hu⟩
    · rw [zero_add]
      exact hy.imp_right fun ⟨m,hm,hv⟩ => ⟨m,hm.trans (Nat.le_add_left _ _),hv⟩
    rcases hy with rfl | ⟨j,hj,hv⟩
    · rw [add_zero]
      exact Or.inr ⟨i,hi.trans (Nat.le_add_right _ _),hu⟩
    exact Or.inr ⟨i+j+1,by omega,hu.add hv⟩

theorem near_one (hx : RBox b P x) : (words b P).near 1 x :=
  Or.inr ⟨b,by simp,hx⟩

theorem near_box {t : ℕ} (hx : (words b P).near t x) : RBox ((b+1)*t) P x := by
  rcases hx with rfl | ⟨m,hm,hv⟩
  · exact RBox.zero P _
  · exact hv.mono (by omega)

def enum (T : Finset V) (j : Fin T.card) : V := T.equivFin.symm j

theorem total_box {T A : Finset V} (hA : A ⊆ T) :
    IBox 0 (enum T) (Balls.total A) := by
  let z := fun x => if x ∈ A then (1:ℤ) else 0
  refine ⟨fun j => z (enum T j), ?_, ?_⟩
  · intro j
    by_cases hx : enum T j ∈ A <;> simp [z,hx]
  · have he : ev (enum T) (fun j => z (enum T j)) = ∑ x : T, z x.1 • x.1 :=
      T.equivFin.symm.sum_comp (fun x : T => z x.1 • x.1)
    rw [he,univ_eq_attach, sum_attach T (fun x => z x • x)]
    simp only [z,ite_smul,one_smul,zero_smul]
    rw [sum_ite_mem, inter_eq_right.mpr hA]
    rfl

theorem IBox.sub (hx : IBox b P x) (hy : IBox b P y) : IBox (b+1) P (x-y) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  refine ⟨fun i => z i-w i,?_,?_⟩
  · intro i
    rw [pow_succ,mul_two]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hz i) (hw i))
  · simp only [ev, sub_smul, sum_sub_distrib]

theorem spans_box {T : Finset V} {t : ℕ} {x₀ : V}
    (hx : (words b P).spans T t (x-x₀)) :
    RBox ((b+1)*t+1) (Fin.append P (Fin.append (fun _ : Fin 1 => x₀) (enum T))) x := by
  obtain ⟨A,hA,B,hB,hu⟩ := hx
  have h := (near_box hu).append ((IBox.one x₀ 1).append ((total_box hA).sub (total_box hB)))
  rwa [show x-x₀-(Balls.total A-Balls.total B)+(x₀+(Balls.total A-Balls.total B)) = x by abel] at h

theorem iBox_as_map [Module ℚ V] (h : IBox b P x) :
    IntegralBox b (Fintype.linearCombination ℚ P) x := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨z,hz,by simp only [Fintype.linearCombination_apply, Short.rat, Int.cast_smul_eq_zsmul,ev]⟩

theorem rBox_as_map [Module ℚ V] (h : RBox b P x) :
    RationalBox b (Fintype.linearCombination ℚ P) x := by
  obtain ⟨D,z,hp,hd,hz,he⟩ := h
  exact ⟨D,z,hp,hd,hz,by
    rw [he]
    simp only [Fintype.linearCombination_apply,Short.rat,Int.cast_smul_eq_zsmul,ev]⟩

#print axioms spans_box
#print axioms rBox_as_map
end Cyclic.Denom.Exact
end
