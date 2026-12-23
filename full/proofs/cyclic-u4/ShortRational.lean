import ShortBases

/-! Clear denominators one row at a time. Products never involve
the number of equations. -/

namespace Cyclic.Short

open Matrix
variable {ι : Type} {d B n : ℕ}

/-- Entrywise bound on reduced numerators and denominators. -/
def SmallRat (B : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ B ∧ x.den ≤ B

/-- One positive common denominator, which can depend on the vector. -/
def SmallVec (B : ℕ) (x : Fin d → ℚ) : Prop :=
  ∃ (q : ℕ) (z : Fin d → ℤ), 0 < q ∧ q ≤ B ∧ (∀ j, (z j).natAbs ≤ B) ∧
    (q : ℚ) • x = rat z

/-- A sparse bound would also suffice; the product of denominators
gives a convenient upper bound even when the index type is empty. -/
theorem clear_denominators [Fintype ι] (x : ι → ℚ) (hx : ∀ i, SmallRat B (x i)) :
    ∃ (q : ℕ) (z : ι → ℤ), 0 < q ∧ q ≤ B^Fintype.card ι ∧
      (∀ i, (z i).natAbs ≤ B^(Fintype.card ι + 1)) ∧ ∀ i, (q : ℚ) * x i = z i := by
  let q := ∏ i, (x i).den
  have hq : q ≤ B^Fintype.card ι := by
    simpa using Finset.prod_le_prod' (s := Finset.univ) (fun i _ => (hx i).2)
  refine ⟨q, fun i => ((q / (x i).den : ℕ) : ℤ) * (x i).num,
    Finset.prod_pos (fun i _ => Rat.den_pos _), hq, ?_, ?_⟩
  · intro i
    rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
    exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans hq) (hx i).1
  · intro i
    have hd : (x i).den ∣ q :=
      Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← mul_assoc,
      ← Nat.cast_mul, Nat.div_mul_cancel hd]

theorem smallVec_of_entries (hB : 0 < B) {x : Fin d → ℚ} (hx : ∀ j, SmallRat B (x j)) :
    SmallVec (B^(d+1)) x := by
  obtain ⟨q,z,hp,hq,hz,he⟩ := clear_denominators x hx
  rw [Fintype.card_fin] at hq hz
  exact ⟨q,z,hp,hq.trans (Nat.pow_le_pow_right hB (Nat.le_succ _)),hz,funext he⟩

theorem SmallVec.mono {x : Fin d → ℚ} (hx : SmallVec B x) {L : ℕ} (hle : B ≤ L) :
    SmallVec L x := by
  obtain ⟨q,z,hp,hq,hz,he⟩ := hx
  exact ⟨q,z,hp,hq.trans hle,fun i => (hz i).trans hle,he⟩

theorem smallVec_rat (hB : 0 < B) {z : Fin d → ℤ} (hz : ∀ j, (z j).natAbs ≤ B) :
    SmallVec B (rat z) :=
  ⟨1,z,Nat.one_pos,hB,hz,by simp⟩

theorem clear_equation (a : Fin d → ℚ) (b : ℚ) (ha : ∀ j, SmallRat B (a j)) (hb : SmallRat B b) :
    ∃ (q : ℕ) (z : Fin d → ℤ) (w : ℤ), 0 < q ∧ q ≤ B^(d+1) ∧
      (∀ j, (z j).natAbs ≤ B^(d+2)) ∧ w.natAbs ≤ B^(d+2) ∧
      (∀ j, (q : ℚ) * a j = z j) ∧ (q : ℚ) * b = w := by
  let f : Option (Fin d) → ℚ := fun i => i.elim b a
  have hf : ∀ i, SmallRat B (f i) := by
    rintro (_ | j)
    · exact hb
    · exact ha j
  obtain ⟨q,z,hp,hq,hz,he⟩ := clear_denominators f hf
  rw [Fintype.card_option, Fintype.card_fin] at hq hz
  exact ⟨q,fun j => z (some j),z none,hp,hq,fun j => hz (some j),hz none,
    fun j => he (some j),he none⟩

theorem solve_rat (A : ι → Fin d → ℚ) (b : ι → ℚ)
    (hA : ∀ i j, SmallRat B (A i j)) (hb : ∀ i, SmallRat B (b i))
    (h : ∃ x : Fin d → ℚ, ∀ i, ∑ j, A i j * x j = b i) :
    ∃ x : Fin d → ℚ, SmallVec (bound d (B^(d+2))) x ∧ ∀ i, ∑ j, A i j * x j = b i := by
  choose q Z w hq _ hZ hw he hf using fun i => clear_equation (A i) (b i) (hA i) (hb i)
  have eqn (x : Fin d → ℚ) (i : ι) :
      (∑ j, (Z i j : ℚ) * x j = w i) ↔ (∑ j, A i j * x j = b i) := by
    simp only [← he, ← hf, mul_assoc, ← Finset.mul_sum]
    exact mul_right_inj' (Nat.cast_ne_zero.mpr (hq i).ne')
  obtain ⟨x,hx⟩ := h
  obtain ⟨p⟩ := exists_pivot Z hZ
  refine ⟨p.lift (fun i => (w i : ℚ)),
    ⟨p.D,p.num w,p.D_pos,p.D_le.trans height_le_bound,p.num_le w hw,?_⟩,?_⟩
  · funext j
    rw [Pi.smul_apply, smul_eq_mul, p.lift_num, mul_div_cancel₀ _ p.D_ne]
    rfl
  · intro i
    exact (eqn _ i).mp (p.lift_solves _ ⟨x,fun t => (eqn x t).mpr (hx t)⟩ i)

theorem clear_bound (hn : 2 ≤ n) (hd : d ≤ n) :
    (2^n)^(d+2) ≤ 2^(n^3) := by
  rw [← pow_mul, show n^3 = n * n^2 by ring]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by nlinarith))

theorem solve_rat_bits (A : ι → Fin d → ℚ) (b : ι → ℚ)
    (hn : 2 ≤ n) (hd : d ≤ n) (hA : ∀ i j, SmallRat (2^n) (A i j))
    (hb : ∀ i, SmallRat (2^n) (b i))
    (h : ∃ x : Fin d → ℚ, ∀ i, ∑ j, A i j * x j = b i) :
    ∃ x : Fin d → ℚ, SmallVec (2^(n^15)) x ∧ ∀ i, ∑ j, A i j * x j = b i := by
  obtain ⟨x,hx,he⟩ := solve_rat A b hA hb h
  have h3 : n ≤ n^3 := Nat.le_self_pow (by decide) _
  refine ⟨x,hx.mono ?_,he⟩
  rw [show n^15 = (n^3)^5 by ring]
  exact bound_le (hn.trans h3) (hd.trans h3) (clear_bound hn hd)

/-- Independent, nonzero rescalings preserve the span, even for an
infinite family. -/
theorem span_rescale (v : ι → Fin d → ℚ) (z : ι → Fin d → ℤ) (q : ι → ℕ)
    (hq : ∀ i, 0 < q i) (he : ∀ i, (q i : ℚ) • v i = rat (z i)) :
    Submodule.span ℚ (Set.range (fun i => rat (z i))) = Submodule.span ℚ (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change rat (z i) ∈ Submodule.span ℚ (Set.range v)
    rw [← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hn : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hq i).ne'
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ hn, he]
    exact Submodule.subset_span (Set.mem_range_self i)

theorem projection_rat (A : ι → Fin d → ℚ) (hA : ∀ i, SmallVec B (A i)) :
    ∃ P : Matrix (Fin d) (Fin d) ℤ, (∀ i j, (P i j).natAbs ≤ bound d B) ∧
      LinearMap.ker (P.map (fun z => (z : ℚ))).mulVecLin = Submodule.span ℚ (Set.range A) := by
  unfold SmallVec at hA
  choose q Z hq _ hZ h using hA
  obtain ⟨p⟩ := exists_pivot Z hZ
  exact ⟨p.proj, p.proj_le, p.ker_proj.trans (span_rescale A Z q hq h)⟩

#print axioms clear_denominators
#print axioms solve_rat
#print axioms solve_rat_bits
#print axioms projection_rat

end Cyclic.Short
