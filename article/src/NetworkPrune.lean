import NetworkDefs

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

variable {X Y : Type} [Fintype X] [Fintype Y]

lemma num_union (P Q : X → Prop) :
    num (fun x => P x ∨ Q x) ≤ num P + num Q := by
  simp only [num_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : P i <;> by_cases e : Q i <;> simp [h,e]

lemma num_map [Nonempty X] (P : X → Prop) (f : X → Y) :
    num (fun y => ∃ x, P x ∧ y = f x) ≤ num P := by
  let g : {y : Y // ∃ x, P x ∧ y = f x} → X := fun y => y.property.choose
  let u (y : Y) : X := if h : ∃ x, P x ∧ y = f x then g ⟨y,h⟩ else Classical.arbitrary X
  have hu (y : Y) (h : ∃ x, P x ∧ y = f x) : P (u y) ∧ y = f (u y) := by
    simp only [u,dif_pos h]
    exact h.choose_spec
  exact num_inj u (fun y h => (hu y h).1)
    (fun x y hx hy h => (hu x hx).2.trans ((congrArg f h).trans (hu y hy).2.symm))

def del (z : H) (P : H → Prop) (p : H × H) : Prop :=
  (∃ t, P t ∧ p = (t,z-t)) ∨ (∃ t, P t ∧ p = (z,t-z)) ∨ (∃ t, P t ∧ p = (t-z,z))

lemma num_del (z : H) (P : H → Prop) : num (del z P) ≤ 3 * num P := by
  unfold del
  refine (num_union _ _).trans (le_trans (add_le_add (num_map P (fun t => (t,z-t)))
    ((num_union _ _).trans (add_le_add (num_map P (fun t => (z,t-z)))
      (num_map P (fun t => (t-z,z)))))) ?_)
  linarith

def escape (R : Rel H d) (z : H) (W : Space d) (t : H) :=
  ∃ c, batch R z t c ∧ rat c ∉ W

def Robust (n : ℕ) (R : Rel H d) :=
  ∀ (z : H) (W : Space d), ¬ hull (occ R z) ≤ W →
    size H ≤ (300 * (n:ℝ)) * num (escape R z W)

def totalRank (R : Rel H d) : ℝ := ∑ z, (rk (hull (occ R z)) : ℝ)

lemma totalRank_le (R : Rel H d) (hd : d ≤ n) : totalRank R ≤ size H * n := by
  calc
    _ ≤ ∑ _ : H, (n : ℝ) :=
      sum_le_sum (fun _ _ => Nat.cast_le.mpr ((rk_le _).trans hd))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; rfl

omit [Fintype H] in
lemma trim_mono (R : Rel H d) {E E' : H × H → Prop} (h : ∀ p, E p → E' p) (z : H) :
    occ (trim R E') z ⊆ occ (trim R E) z := by
  rintro c ⟨t,u,v,r|r|r⟩
  · exact ⟨t,u,v,Or.inl ⟨mt (h _) r.1,r.2⟩⟩
  · exact ⟨t,u,v,Or.inr (Or.inl ⟨mt (h _) r.1,r.2⟩)⟩
  · exact ⟨t,u,v,Or.inr (Or.inr ⟨mt (h _) r.1,r.2⟩)⟩

omit [Fintype H] in
lemma trim_le (R : Rel H d) (E : H × H → Prop) (z : H) (W : Space d) :
    hull (occ (trim R (fun p => E p ∨ del z (escape (trim R E) z W) p)) z) ≤ W := by
  apply hull_le
  intro c hc
  by_contra h
  obtain ⟨t,u,v,r|r|r⟩ := hc
  · exact r.1 (Or.inr (Or.inl ⟨t,⟨c,⟨u,v,Or.inl ⟨fun e => r.1 (Or.inl e),r.2⟩⟩,h⟩,rfl⟩))
  · exact r.1 (Or.inr (Or.inr (Or.inl ⟨t,⟨c,⟨u,v,Or.inr
      (Or.inl ⟨fun e => r.1 (Or.inl e),r.2⟩)⟩,h⟩,rfl⟩)))
  · exact r.1 (Or.inr (Or.inr (Or.inr ⟨t,⟨c,⟨u,v,Or.inr
      (Or.inr ⟨fun e => r.1 (Or.inl e),r.2⟩)⟩,h⟩,rfl⟩)))

lemma drop (R : Rel H d) (E : H × H → Prop) (z : H) (W : Space d)
    (h : ¬ hull (occ (trim R E) z) ≤ W) :
    totalRank (trim R (fun p => E p ∨ del z (escape (trim R E) z W) p)) + 1 ≤
      totalRank (trim R E) := by
  let E' := fun p => E p ∨ del z (escape (trim R E) z W) p
  have hm (y : H) : hull (occ (trim R E') y) ≤ hull (occ (trim R E) y) :=
    hull_mono (trim_mono R (fun _ => Or.inl) y)
  have hs : rk (hull (occ (trim R E') z)) < rk (hull (occ (trim R E) z)) :=
    rk_lt (lt_of_le_not_ge (hm z) (fun h' => h (h'.trans (trim_le R E z W))))
  have h1 : (1 : ℝ) = ∑ y : H, if y = z then (1 : ℝ) else 0 := by simp
  unfold totalRank
  rw [h1,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases e : y = z
  · subst y
    rw [if_pos rfl]
    exact_mod_cast hs
  · rw [if_neg e,add_zero]
    exact Nat.cast_le.mpr (rk_mono (hm y))

/-- Minimizing deletion cost plus rank gives simultaneous robustness in all three roles. -/
theorem prune (R : Rel H d) (hn : 2 ≤ n) (hd : d ≤ n) :
    ∃ E : H × H → Prop, num E ≤ size H ^ 2 / 100 ∧ Robust n (trim R E) := by
  let score := fun E : H × H → Prop => 100 * (n : ℝ) * num E + size H * totalRank (trim R E)
  obtain ⟨E,_,hE⟩ := exists_min_image univ score univ_nonempty
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨E,?_,?_⟩
  · have h := hE (fun _ => False) (mem_univ _)
    have h' := mul_le_mul_of_nonneg_left (totalRank_le (trim R (fun _ => False)) hd)
      (size_nonneg H)
    have hr : 0 ≤ totalRank (trim R E) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have h0 := mul_nonneg (size_nonneg H) hr
    have hs : num (fun _ : H × H => False) = 0 := by simp [num]
    dsimp only [score] at h
    rw [hs] at h
    apply le_of_mul_le_mul_left _ hn'
    linarith
  · intro z W hw
    let P := escape (trim R E) z W
    have h := hE (fun p => E p ∨ del z P p) (mem_univ _)
    have h1 := mul_le_mul_of_nonneg_left (drop R E z W hw) (size_nonneg H)
    have h2 := mul_le_mul_of_nonneg_left ((num_union E (del z P)).trans
      (add_le_add le_rfl (num_del z P))) (show (0 : ℝ) ≤ 100 * n by positivity)
    dsimp only [score, P] at *
    linarith

#print axioms prune

end Cyclic.Network
end
