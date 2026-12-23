import CoordGeometry

/-!
# Right-invariant chain distance and the generator word distance
Chains use either orientation of every move. The two one-step costs thus
produce exactly the smaller of the forward and backward coordinate norms.
-/
noncomputable section
namespace Cyclic.Coord
set_option autoImplicit false
variable {d : ℕ}

/-- For passing quantitative bounds through the infimum, including zero constants. -/
lemma le_mul_inf {s : Set ℝ} {a L : ℝ} (hs : s.Nonempty) (hL : 0 ≤ L)
    (h : ∀ r ∈ s, a ≤ L * r) : a ≤ L * sInf s := by
  rcases hL.eq_or_lt with e|e
  · obtain ⟨r,hr⟩ := hs
    simpa [← e] using h r hr
  rw [mul_comm, ← div_le_iff₀ e]
  exact le_csInf hs (fun r hr => (div_le_iff₀ e).mpr (by rw [mul_comm]; exact h r hr))

namespace Model
variable {G : Model d} {S : Vec d → Prop} {x y z : Vec d} {r t : ℝ}

namespace Chain

lemma nonneg (h : G.Chain S x y r) : 0 ≤ r := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih | back _ _ ih => exact add_nonneg ih (norm_nonneg _)

lemma append (h : G.Chain S x y r) (k : G.Chain S y z t) :
    G.Chain S x z (r+t) := by
  induction k with
  | refl => simpa
  | step _ hb ih => rw [← add_assoc]; exact ih.step hb
  | back _ hb ih => rw [← add_assoc]; exact ih.back hb

lemma single (G : Model d) (x : Vec d) {b} (hb : S b) :
    G.Chain S x (G.mul b x) ‖b‖ := by
  simpa only [zero_add] using (Chain.refl (G := G) (S := S) x).step hb

lemma reverse_single (G : Model d) (x : Vec d) {b} (hb : S b) :
    G.Chain S x (G.mul (G.inv b) x) ‖b‖ := by
  simpa only [zero_add] using (Chain.refl (G := G) (S := S) x).back hb

lemma symm (h : G.Chain S x y r) : G.Chain S y x r := by
  induction h with
  | refl => exact .refl _
  | @step y r _ b hb ih =>
    have h := reverse_single G (G.mul b y) hb
    rw [G.inv_mul_cancel] at h
    rw [add_comm]
    exact h.append ih
  | @back y r _ b hb ih =>
    have h := single G (G.mul (G.inv b) y) hb
    rw [G.mul_inv_cancel] at h
    rw [add_comm]
    exact h.append ih

lemma translate (h : G.Chain S x y r) (z : Vec d) :
    G.Chain S (G.mul x z) (G.mul y z) r := by
  induction h with
  | refl => exact .refl _
  | step _ hb ih => rw [G.assoc]; exact ih.step hb
  | back _ hb ih => rw [G.assoc]; exact ih.back hb

lemma reroot (h : G.Chain S x y r) (he : G.EquivMod x z) :
    ∃ u, G.Chain S z u r ∧ G.EquivMod y u := by
  obtain ⟨b,hb,rfl⟩ := equiv_iff.mp he
  exact ⟨_,h.translate b,G.equiv_mul hb _⟩

lemma weaken (h : G.Chain S x y r) {T : Vec d → Prop} (hT : ∀ a, S a → T a) :
    G.Chain T x y r := by
  induction h with
  | refl => exact .refl _
  | step _ hb ih => exact ih.step (hT _ hb)
  | back _ hb ih => exact ih.back (hT _ hb)

lemma telescoping {F : Vec d → ℂ} {L : ℝ} (h : G.Chain S x y r)
    (hs : ∀ b, S b → ∀ u, ‖F (G.mul b u) - F u‖ ≤ L * ‖b‖) :
    ‖F x - F y‖ ≤ L * r := by
  induction h with
  | refl => simp
  | @step y r _ b hb ih =>
    rw [mul_add]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F y) _).trans
    rw [norm_sub_rev (F y)]
    exact add_le_add ih (hs b hb y)
  | @back y r _ b hb ih =>
    rw [mul_add]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (F y) _).trans
    exact add_le_add ih (by simpa only [G.mul_inv_cancel] using hs b hb (G.mul (G.inv b) y))

end Chain

def isAxis (b : Vec d) : Prop := ∃ i t, b = axis i t

variable (G)

lemma ordered_word (b x : Vec d) :
    ∃ r, G.Chain isAxis x (G.mul b x) r ∧ r ≤ d * ‖b‖ := by
  suffices ∀ n : ℕ, n ≤ d → ∀ y, ∃ r,
      G.Chain isAxis y (G.mul (cut b n) y) r ∧ r ≤ n * ‖b‖ by
    simpa using this d le_rfl x
  intro n hn
  induction n with
  | zero =>
    intro y
    exact ⟨0, by simpa using Chain.refl (G := G) (S := isAxis) y, by simp⟩
  | succ n ih =>
    intro y
    let i : Fin d := ⟨n,hn⟩
    have hc := Chain.single (S := isAxis) G y (b := axis i (b i)) ⟨_,_,rfl⟩
    obtain ⟨r,hr,hle⟩ := ih (by omega) (G.mul (axis i (b i)) y)
    rw [G.cut_succ b i, G.assoc]
    refine ⟨_,hc.append hr,?_⟩
    rw [norm_axis,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add hle (abs_coord_le b i)

lemma costs_nonempty (x y : Vec d) : (G.costs (fun _ => True) x y).Nonempty := by
  have hc := Chain.single (S := fun _ => True) G x (b := G.mul y (G.inv x)) trivial
  rw [G.inv_mul_cancel_right] at hc
  exact ⟨_,y,hc,.refl _⟩

lemma word_costs_nonempty (x y : Vec d) : (G.costs isAxis x y).Nonempty := by
  obtain ⟨r,h,_⟩ := G.ordered_word (G.mul y (G.inv x)) x
  rw [G.inv_mul_cancel_right] at h
  exact ⟨r,y,h,.refl _⟩

lemma costs_bddBelow (S : Vec d → Prop) (x y : Vec d) : BddBelow (G.costs S x y) :=
  ⟨0,by rintro _ ⟨_,h,_⟩; exact h.nonneg⟩

variable {G}
lemma costs_symm (h : r ∈ G.costs S x y) : r ∈ G.costs S y x := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨u,hu,heu⟩ := hz.symm.reroot he
  exact ⟨u,hu,heu.symm⟩

lemma costs_trans (h : r ∈ G.costs S x y) (k : t ∈ G.costs S y z) :
    r+t ∈ G.costs S x z := by
  obtain ⟨u,hu,heu⟩ := h
  obtain ⟨v,hv,hev⟩ := k
  obtain ⟨w,hw,hew⟩ := hv.reroot heu.symm
  exact ⟨w,hu.append hw,hew.symm.trans hev⟩

lemma costs_congr {x' y'} (hx : G.EquivMod x x') (hy : G.EquivMod y y') :
    G.costs S x y = G.costs S x' y' := by
  have aux {a b a' b' : Vec d} (ha : G.EquivMod a a') (hb : G.EquivMod b b') :
      G.costs S a b ⊆ G.costs S a' b' := by
    rintro r ⟨u,hu,heu⟩
    obtain ⟨v,hv,hev⟩ := hu.reroot ha
    exact ⟨v,hv,hev.symm.trans (heu.trans hb)⟩
  exact Set.Subset.antisymm (aux hx hy) (aux hx.symm hy.symm)

lemma Chain.expand (h : G.Chain S x y r) :
    ∃ t, G.Chain isAxis x y t ∧ t ≤ d * r := by
  induction h with
  | refl => exact ⟨0,.refl _,by simp⟩
  | @step y r _ b _ ih =>
    obtain ⟨t,ht,hle⟩ := ih
    obtain ⟨s,hs,hse⟩ := G.ordered_word b y
    exact ⟨_,ht.append hs,by rw [mul_add]; exact add_le_add hle hse⟩
  | @back y r _ b _ ih =>
    obtain ⟨t,ht,hle⟩ := ih
    obtain ⟨s,hs,hse⟩ := G.ordered_word b (G.mul (G.inv b) y)
    rw [G.mul_inv_cancel] at hs
    exact ⟨_,ht.append hs.symm,by rw [mul_add]; exact add_le_add hle hse⟩

variable (G)

lemma dist_nonneg (x y : Vec d) : 0 ≤ G.dist x y :=
  Real.sInf_nonneg (by rintro _ ⟨_,h,_⟩; exact h.nonneg)

lemma dist_le_cost (h : r ∈ G.costs (fun _ => True) x y) : G.dist x y ≤ r :=
  csInf_le (G.costs_bddBelow _ _ _) h

lemma dist_le_chain (h : G.Chain S x y r) : G.dist x y ≤ r :=
  G.dist_le_cost ⟨y,h.weaken (fun _ _ => trivial),.refl _⟩

lemma dist_symm (x y : Vec d) : G.dist x y = G.dist y x :=
  congrArg sInf (Set.ext (fun _ => ⟨costs_symm,costs_symm⟩))

lemma dist_triangle (x y z : Vec d) : G.dist x z ≤ G.dist x y + G.dist y z := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (G.costs_nonempty x y)
  intro a ha
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  exact le_csInf (G.costs_nonempty y z) (fun b hb =>
    sub_le_iff_le_add'.mpr (G.dist_le_cost (costs_trans ha hb)))

lemma dist_congr {x' y'} (hx : G.EquivMod x x') (hy : G.EquivMod y y') :
    G.dist x y = G.dist x' y' := congrArg sInf (costs_congr hx hy)

lemma dist_zero (h : G.EquivMod x y) : G.dist x y = 0 :=
  le_antisymm (G.dist_le_cost ⟨_,.refl x,h⟩) (G.dist_nonneg _ _)

@[simp] lemma dist_self (x : Vec d) : G.dist x x = 0 := G.dist_zero (.refl _)

lemma dist_step (b x : Vec d) : G.dist x (G.mul b x) ≤ ‖b‖ :=
  G.dist_le_chain (Chain.single (S := fun _ => True) _ _ trivial)

lemma dist_min (b x : Vec d) : G.dist x (G.mul b x) ≤ min ‖b‖ ‖G.inv b‖ := by
  refine le_min (G.dist_step b x) ?_
  rw [G.dist_symm]
  simpa using G.dist_step (G.inv b) (G.mul b x)

lemma dist_displacement (x y : Vec d) : G.dist x y ≤ ‖G.mul y (G.inv x)‖ := by
  simpa only [G.inv_mul_cancel_right] using G.dist_step (G.mul y (G.inv x)) x

theorem compare_word (x y : Vec d) :
    G.dist x y ≤ G.wordDist x y ∧ G.wordDist x y ≤ d * G.dist x y := by
  constructor
  · apply le_csInf (G.word_costs_nonempty x y)
    rintro r ⟨z,h,he⟩
    exact G.dist_le_cost ⟨_,h.weaken (fun _ _ => trivial),he⟩
  · apply le_mul_inf (G.costs_nonempty x y) (Nat.cast_nonneg _)
    rintro r ⟨z,h,he⟩
    obtain ⟨t,ht,hle⟩ := h.expand
    exact (csInf_le (G.costs_bddBelow isAxis x y) ⟨_,ht,he⟩).trans hle

lemma chain_exists (x y : Vec d) : ∃ r, G.Chain (fun _ => True) x y r := by
  have h := Chain.single (S := fun _ => True) G x (b := G.mul y (G.inv x)) trivial
  rw [G.inv_mul_cancel_right] at h
  exact ⟨_,h⟩

lemma groupDist_le (h : G.Chain (fun _ => True) x y r) : G.groupDist x y ≤ r :=
  csInf_le (s := {r | G.Chain (fun _ => True) x y r}) ⟨0,fun _ h => Chain.nonneg h⟩ h

lemma groupDist_right (x y z : Vec d) :
    G.groupDist (G.mul x z) (G.mul y z) = G.groupDist x y := by
  apply congrArg sInf
  ext r
  change G.Chain _ _ _ _ ↔ G.Chain _ _ _ _
  exact ⟨fun h => by simpa using h.translate (G.inv z),fun h => h.translate z⟩

theorem dist_quotient (x y : Vec d) :
    G.dist x y = sInf {r | ∃ z, G.EquivMod z y ∧ G.groupDist x z = r} := by
  refine le_antisymm (le_csInf ⟨_,y,.refl _,rfl⟩ ?_) (le_csInf (G.costs_nonempty x y) ?_)
  · rintro _ ⟨z,he,rfl⟩
    exact le_csInf (G.chain_exists x z) (fun _ h => G.dist_le_cost ⟨z,h,he⟩)
  · rintro _ ⟨z,h,he⟩
    have hb : BddBelow {r | ∃ z, G.EquivMod z y ∧ G.groupDist x z = r} := by
      refine ⟨0,?_⟩
      rintro _ ⟨u,_,rfl⟩
      exact Real.sInf_nonneg (fun _ h => Chain.nonneg h)
    exact (csInf_le hb ⟨z,he,rfl⟩).trans (G.groupDist_le h)

end Model
#print axioms Model.dist_quotient
#print axioms Model.compare_word
#print axioms Model.groupDist_right
end Cyclic.Coord
