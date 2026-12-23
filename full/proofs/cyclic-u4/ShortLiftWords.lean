import ShortLiftVariance

/-! Track the horizontal and vertical parts of the same weighted word.
Three differences suffice per corrected input, hence nine per defect. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Short.Lift
open Cube Counting
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V] {F : H → V}
variable {S : H → Prop} {s t j D n p e : ℕ} {u v : H} {x y : V}

def Weighted (F : H → V) (S : H → Prop) (j s : ℕ) (h : H) (x : V) : Prop :=
  ∃ (a b : Fin s → H) (c : Fin s → ℤ),
    (∀ i, S (a i) ∧ S (b i) ∧ (c i).natAbs < 2^j) ∧
    h = ∑ i, c i • (a i - b i) ∧ x = ∑ i, c i • (F (a i) - F (b i))

def Differences [Module ℚ V] (F : H → V) (s : ℕ) (x : V) : Prop :=
  ∃ (a b : Fin s → H) (c : Fin s → ℚ), x = ∑ i, c i • (F (a i) - F (b i))

theorem Weighted.single (F : H → V) (hu : S u) (hv : S v) (h : D < 2^j) :
    Weighted F S j 1 (D • (u-v)) (D • (F u-F v)) := by
  refine ⟨fun _ => u,fun _ => v,fun _ => D,fun _ => ⟨hu,hv,by simpa⟩,?_,?_⟩ <;>
    rw [Fin.sum_univ_one,natCast_zsmul]

theorem Weighted.add (ha : Weighted F S j s u x) (hb : Weighted F S j t v y) :
    Weighted F S j (s+t) (u+v) (x+y) := by
  obtain ⟨a,b,c,h,hu,hx⟩ := ha
  obtain ⟨a',b',c',h',hv,hy⟩ := hb
  refine ⟨Fin.append a a',Fin.append b b',Fin.append c c',?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using h i
    · simpa only [Fin.append_right] using h' i
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,hu,hv]
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,hx,hy]

theorem Weighted.neg (ha : Weighted F S j s u x) : Weighted F S j s (-u) (-x) := by
  obtain ⟨a,b,c,h,hu,hx⟩ := ha
  refine ⟨a,b,-c,fun i => ⟨(h i).1,(h i).2.1,by simpa using (h i).2.2⟩,?_,?_⟩ <;>
    simp only [hx, hu, Pi.neg_apply, neg_smul, sum_neg_distrib]

theorem Weighted.sub (ha : Weighted F S j s u x) (hb : Weighted F S j t v y) :
    Weighted F S j (s+t) (u-v) (x-y) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact ha.add hb.neg

theorem weighted_hit (F : H → V) (hD : D < 2^j) (hu : hit S D.divisors u) :
    ∃ x, Weighted F S j 1 (D • u) x := by
  obtain ⟨d,hd,a,b,ha,hb,he⟩ := hu
  have hw := Weighted.single F ha hb ((Nat.div_le_self D d).trans_lt hD)
  rw [← he,← mul_smul,Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1] at hw
  exact ⟨_,hw⟩

theorem weighted_relation (g : H → V)
    (h : ∀ a, Weighted F S j 3 (D • a) (D • g a)) (a b : H) :
    Balls.relation (fun x => x) F S 9 j (D • defect g a b) := by
  have hw := ((h a).add (h b)).sub (h (a+b))
  rw [← smul_add D a b,sub_self,← smul_add,← smul_sub] at hw
  obtain ⟨l,r,c,hc,he,hv⟩ := hw
  exact ⟨l,r,c,hc,he.symm,hv⟩

variable [Module ℚ V]

theorem Weighted.differences (h : Weighted F S j s u x) (q : ℚ) : Differences F s (q • x) := by
  obtain ⟨a,b,c,_,_,he⟩ := h
  refine ⟨a,b,fun i => q * (c i : ℚ),?_⟩
  rw [he,smul_sum]
  simp only [mul_smul, Int.cast_smul_eq_zsmul]

omit [AddCommGroup H] in
theorem Differences.scale (h : Differences F s x) (q : ℚ) : Differences F s (q • x) := by
  obtain ⟨a,b,c,he⟩ := h
  exact ⟨a,b,fun i => q * c i,by simp only [he,smul_sum,mul_smul]⟩

/-- The centre correction and the two fresh entries in the covering
argument are retained for applications to rows of functions. -/
def Correction (n : ℕ) (F g : H → V) : Prop :=
  (∀ h, Differences F 3 (g h)) ∧
  ∃ (X : Finset H) (T : H → V), len X ≤ ((2:ℝ)^n)^360385 ∧
    (∀ t, Differences F 2 (T t)) ∧
    ∀ h, ∃ t ∈ X, ∃ u v, h+v = t+u ∧ g h = T t + (F u-F v)

theorem correct [Fintype H] (F : H → V) (hp : Nat.Prime p)
    (hann : ∀ h : H, p^e • h = 0) (hD : 0 < D) (hDp : D < p) (hDj : D < 2^j)
    (hT : 2 * (((2:ℝ)^n)^360385)^2 < D.divisors.card)
    (hs : size H ≤ ((2:ℝ)^n)^360385 * num S) :
    ∃ g, Correction n F g ∧ ∀ a b, Balls.relation (fun x => x) F S 9 j (D • defect g a b) := by
  have hq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hh (t : H) : ∃ w, Weighted F S j 2 (D • t) (D • w) := by
    obtain ⟨u,v,rfl,hu,hv⟩ := difference_rep hp hann hDp S hs (by positivity) hT t
    obtain ⟨x,hx⟩ := weighted_hit F hDj hu
    obtain ⟨y,hy⟩ := weighted_hit F hDj hv
    refine ⟨(D : ℚ)⁻¹ • (x-y),?_⟩
    rw [smul_sub,← Nat.cast_smul_eq_nsmul ℚ D ((D : ℚ)⁻¹ • (x-y)), smul_inv_smul₀ hq]
    exact hx.sub hy
  choose T hword using hh
  let R := univ.filter S
  have hpos : 0 < num S := pos_of_mul_pos_right ((size_pos H).trans_le hs) (by positivity)
  have hne : R.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp hpos)
  have hcov : ((univ + R).card : ℝ) ≤ ((2:ℝ)^n)^360385 * R.card := (len_card _).trans hs
  obtain ⟨X,_,hX,h⟩ := ruzsa_covering_add hne hcov
  have hex (z : H) : ∃ w, Weighted F S j 3 (D • z) (D • w) ∧
      ∃ t ∈ X, ∃ u v, z+v = t+u ∧ w = T t + (F u-F v) := by
    obtain ⟨t,ht,y,hy,he⟩ := mem_add.mp (h (mem_univ z))
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hy
    refine ⟨T t + (F u-F v),?_,t,ht,u,v,by rw [← he]; abel,rfl⟩
    rw [← he,smul_add,smul_add D (T t)]
    exact (hword t).add (Weighted.single F (mem_filter.mp hu).2 (mem_filter.mp hv).2 hDj)
  choose g hg he using hex
  have scaled {s : ℕ} {x : V} {u : H} (h : Weighted F S j s u (D • x)) : Differences F s x := by
    have hh := h.differences (D : ℚ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℚ D, inv_smul_smul₀ hq] at hh
  exact ⟨g,⟨fun x => scaled (hg x),X,T,hX,fun t => scaled (hword t),he⟩,
    weighted_relation g hg⟩

#print axioms weighted_relation
#print axioms correct

end Cyclic.Short.Lift
end
