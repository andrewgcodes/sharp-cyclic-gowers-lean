import CoordResolutionGroup

/-! Unit group commutators and mixed derivatives of the universal model. -/
noncomputable section
namespace Cyclic.Coord.Resolution
set_option autoImplicit false
variable {d k : ℕ}

namespace Block
def delta (g h : Block d) := (g.op h).op (h.op g).rev

lemma delta_zero {g h : Block d} (e : g.op h = h.op g) : g.delta h = 0 := by
  rw [delta,e,op_rev]

lemma delta_vertical {g h : Block d} (hg : g.x = 0) (hh : h.x = 0) : g.delta h = 0 := by
  apply delta_zero
  ext <;> simp [op,hg,hh,add_comm]

lemma delta_horizontal {g h : Block d} (ha : g.a = 0) (hb : g.b = 0)
    (ha' : h.a = 0) (hb' : h.b = 0) : g.delta h = 0 := by
  apply delta_zero
  ext <;> simp [op,ha,hb,ha',hb',add_comm]

lemma delta_mixed {g h : Block d} (ha : g.a = 0) (hb : g.b = 0) (hx : h.x = 0) :
    g.delta h = ⟨0,0,fun r => lin (h.a r) g.x,
      fun r => dot (h.b r) g.x + quad (h.a r) g.x⟩ := by
  let b : Block d := ⟨0,0,fun r => lin (h.a r) g.x,
      fun r => dot (h.b r) g.x + quad (h.a r) g.x⟩
  have he : g.op h = b.op (h.op g) := by
    ext <;> simp [b,op,ha,hb,hx]
    simp only [quad,lin_neg,neg_dot,dot_neg]
    ring
  rw [delta,he,assoc,op_rev,op_zero]

end Block

lemma read_axis (t u : Fin k) (a b : Slot d) (r : ℝ) :
    (read (axis (key t a) r) u).get b = if u = t ∧ b = a then r else 0 := by
  simp [key,axis]

lemma read_x_vertical (t u : Fin k) {a : Slot d} (ha : 0 < rank a) (r : ℝ) :
    (read (axis (key t a) r) u).x = 0 := by
  funext i
  have ne : Slot.X i ≠ a := by rintro rfl; simp [rank] at ha
  simp [read,key,axis,ne]

lemma read_translation (t u : Fin k) (i : Fin d) (r : ℝ) :
    (read (axis (key t (.X i)) r) u).a = 0 ∧
    (read (axis (key t (.X i)) r) u).b = 0 := by
  constructor
  · ext j p; simp [read,key,axis]
  · ext j l; simp [read,key,axis]

lemma read_x_axis (t u : Fin k) (i : Fin d) (r : ℝ) :
    (read (axis (key t (.X i)) r) u).x = if u = t then axis i r else 0 := by
  ext j
  by_cases e : u = t <;> simp [e,axis,read,key]

lemma read_comm (x y : Vec (dim d k)) (v : Fin k) (b : Slot d) :
    (U d k).comm x y (key v b) = ((read x v).delta (read y v)).get b := by
  rw [← read_get ((U d k).comm x y), Model.comm,read_mul,read_inv,read_mul,read_mul]
  rfl

def Safe (g : Model d) (i j l : Fin d) : Prop :=
  |g.comm (axis i 1) (axis j 1) l| ≤ 2 ∧ Model.RatHeight 2 (g.bracket i j l)

lemma rat_neg {r : ℝ} (h : Model.RatHeight 2 r) : Model.RatHeight 2 (-r) := by
  obtain ⟨q,rfl,hq,hd⟩ := h
  exact ⟨-q,by simp,by simpa using hq, by simpa using hd⟩

lemma Safe.swap {g : Model d} {i j l : Fin d} (h : Safe g i j l) : Safe g j i l := by
  have he (x y : Vec d) : g.comm y x = -g.comm x y := by
    have hc {z w : Vec d} : g.level 2 (g.comm z w) :=
      g.level_comm (g.level_one z) (g.level_one w)
    have he : g.comm y x = g.inv (g.comm x y) := by
      rw [Model.comm,Model.comm,g.inv_prod (g.mul x y) (g.inv (g.mul y x)),g.inv_inv]
    have hh : g.mul (g.comm y x) (g.comm x y) = 0 := by rw [he,g.inv_mul]
    funext u
    have e := g.mul_low (@hc y x) (@hc x y) u (Nat.lt_succ_of_le (g.degree u))
    rw [hh] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  have hb : g.bracket j i l = -g.bracket i j l := by
    rw [g.bracket_formula,g.bracket_formula,neg_sub]
  constructor
  · rw [he,Pi.neg_apply,abs_neg]; exact h.1
  · rw [hb]; exact rat_neg h.2

lemma safe_zero {g : Model d} {i j l : Fin d}
    (e : ∀ x y : ℝ, g.comm (axis i x) (axis j y) l = 0) : Safe g i j l := by
  refine ⟨by simp [e],0,by simp [Model.bracket,e],by decide,by decide⟩

lemma safe_pair {g : Model d} {i j l : Fin d}
    (e : ∀ x y : ℝ, g.comm (axis i x) (axis j y) l = y * x) : Safe g i j l := by
  have h (x : ℝ) : deriv (fun y => y*x) 0 = x := by
    simp
  refine ⟨by norm_num [e],1,by simp [Model.bracket,e,h],by decide,by decide⟩

lemma safe_binom {g : Model d} {i j l : Fin d}
    (e : ∀ x y : ℝ, g.comm (axis i x) (axis j y) l = y * (x*(x-1)/2)) : Safe g i j l := by
  have h (x : ℝ) : deriv (fun y => y*x) 0 = x := by
    simp
  have h' : deriv (fun x : ℝ => x*(x-1)/2) 0 = -1/2 := by
    simp
  refine ⟨by norm_num [e],-1/2,?_,by decide +kernel,by decide +kernel⟩
  simp only [Model.bracket,e,h,h']
  norm_num

lemma safe_mixed (t u v : Fin k) (i : Fin d) {a : Slot d} (ha : 0 < rank a) (b : Slot d) :
    Safe (U d k) (key t (.X i)) (key u a) (key v b) := by
  have e (x y : ℝ) := read_comm (axis (key t (.X i)) x) (axis (key u a) y) v b
  simp only [Block.delta_mixed (read_translation t v i _).1 (read_translation t v i _).2
    (read_x_vertical u v ha _),read_x_axis] at e
  by_cases ht : v = t
  · simp only [if_pos ht] at e
    cases b with
    | X j | A r p => exact safe_zero e
    | B r j =>
      have he (y : ℝ) : (read (axis (key u a) y) v).a r s(j,i) =
          if v = u ∧ Slot.A r s(j,i) = a then y else 0 := read_axis u v a (.A r s(j,i)) y
      simp only [Block.get,lin_axis,he] at e
      by_cases h : v = u ∧ Slot.A r s(j,i) = a
      · simp only [if_pos h] at e
        exact safe_pair e
      simp [h] at e
      exact safe_zero e
    | C r =>
      have he (y : ℝ) : (read (axis (key u a) y) v).a r s(i,i) =
          if v = u ∧ Slot.A r s(i,i) = a then y else 0 := read_axis u v a (.A r s(i,i)) y
      have hf (y : ℝ) : (read (axis (key u a) y) v).b r i =
          if v = u ∧ Slot.B r i = a then y else 0 := read_axis u v a (.B r i) y
      simp only [Block.get,dot_axis,quad_axis,he,hf] at e
      by_cases h : v = u ∧ Slot.A r s(i,i) = a
      · obtain ⟨rfl,rfl⟩ := h
        simp at e
        exact safe_binom e
      by_cases h' : v = u ∧ Slot.B r i = a
      · simp only [if_neg h,if_pos h',zero_mul,add_zero] at e
        exact safe_pair e
      simp only [if_neg h,if_neg h',zero_mul,add_zero] at e
      exact safe_zero e
  cases b <;> apply safe_zero <;> simpa [Block.get,ht] using e

lemma safe_key (t u v : Fin k) (a b c : Slot d) :
    Safe (U d k) (key t a) (key u b) (key v c) := by
  by_cases ha : 0 < rank a
  · by_cases hb : 0 < rank b
    · apply safe_zero
      intro x y
      rw [read_comm,Block.delta_vertical (read_x_vertical _ _ ha _) (read_x_vertical _ _ hb _),
        Block.zero_get]
    cases b with
    | X i => exact (safe_mixed u t v i ha c).swap
    | _ => simp [rank] at hb
  cases a with
  | X i =>
    by_cases hb : 0 < rank b
    · exact safe_mixed t u v i hb c
    cases b with
    | X j =>
      apply safe_zero
      intro x y
      rw [read_comm,Block.delta_horizontal (read_translation _ _ _ _).1
        (read_translation _ _ _ _).2 (read_translation _ _ _ _).1
        (read_translation _ _ _ _).2,Block.zero_get]
    | _ => simp [rank] at hb
  | _ => simp [rank] at ha

theorem heights (d k : ℕ) : (U d k).Rationality 2 ∧ (U d k).PresentationHeight 2 := by
  have hs : ∀ i j l, Safe (U d k) i j l :=
    all_keys fun t a => all_keys fun u b => all_keys fun v c => safe_key t u v a b c
  exact ⟨fun i j l => (hs i j l).2,fun i j l => by simpa using (hs i j l).1⟩

#print axioms heights
end Cyclic.Coord.Resolution
