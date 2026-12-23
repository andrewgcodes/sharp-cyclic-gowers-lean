import OrdersMomentsCommon

/-! A single normalized primitive at arbitrary order, including the order-zero
and order-one boundary cases for integral differences. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k m d : ℕ} {H A J : Type} [AddCommGroup H] [AddCommGroup A]

lemma signed_map (e : Fin d ↪ Fin k) (u : Word d) (f : Word k → A) :
    signed (u.map e) f = signed u (fun t => f (t.map e)) := by
  induction u using Finset.induction_on generalizing f with
  | empty => simp [signed]
  | @insert i u hi ih =>
    rw [map_insert,signed_insert (by simpa using hi),signed_insert hi,ih,ih]
    simp only [map_insert]

lemma integral_reindex {f : H → J → ℝ} {u : Word k} (hu : u.card = d)
    (h : ∀ c, ∃ z, diff u f c = castRow z) (c : Params d H) :
    ∃ z, diff univ f c = castRow z := by
  let e : Fin d ↪ Fin k :=
    (equivFinOfCardEq hu).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ u))
  have he : (univ.map e) = u := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨l,_,rfl⟩ := mem_map.mp hj
      exact ((equivFinOfCardEq hu).symm l).2
    · simp [hu]
  let t := Function.extend e c.1 (0 : Steps k H)
  obtain ⟨z,hz⟩ := h (t,c.2)
  refine ⟨z,?_⟩
  rw [← hz,diff,diff,← he,signed_map]
  apply signed_congr
  intro v _
  simp only [slot_eq,sum_map,t,e.injective.extend_apply]

lemma diff_singleton (i : Fin k) (f : H → A) (c : Params k H) :
    diff {i} f c = f c.2 - f (c.2 + c.1 i) := by
  rw [show ({i} : Word k) = insert i ∅ by rfl,diff_insert (notMem_empty _)]
  simp [diff,signed,slot_eq]

def center (k m : ℕ) (f : H → J → ℝ) : H → J → ℝ :=
  if m < k then f - fun _ => f 0 else f

lemma center_diff {u : Word k} (hu : u.card ≤ m) (f : H → J → ℝ) (c : Params k H) :
    diff uᶜ (center k m f) c = diff uᶜ f c := by
  unfold center
  split
  next hm =>
    have hn : uᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin]; omega)
    rw [diff_sub,diff_const _ hn,sub_zero]
  next => rfl

lemma low_integral {f : H → J → ℝ} {d : ℕ} (h : ∀ c : Params d H, ∃ z,
    diff univ f c = castRow z) (hd : d ≤ 1) (hf : d = 1 → f 0 = 0) (x : H) :
    ∃ z, f x = castRow z := by
  rcases Nat.eq_zero_or_pos d with h₀|h₁
  · subst d
    obtain ⟨z,hz⟩ := h (0,x)
    exact ⟨z,by simpa [diff,signed,slot_eq] using hz⟩
  · have hd' : d = 1 := by omega
    subst d
    obtain ⟨z,hz⟩ := h (fun _ => x,0)
    rw [show (univ : Word 1) = {0} by ext i; simp [Subsingleton.elim i 0],
      diff_singleton] at hz
    simp only [hf rfl,zero_add,zero_sub] at hz
    refine ⟨-z,?_⟩
    rw [show castRow (-z) = -castRow z by ext; simp [castRow],← hz,neg_neg]

structure Primitive (k m : ℕ) (B : ℝ) (f : H → J → ℝ) : Prop where
  size : ∀ x j, |f x j| ≤ 2 * (volume k * (volume k * B))
  integral : ∀ c : Params (k-m) H, ∃ z, diff univ f c = castRow z
  origin : m < k → f 0 = 0
  integer : k ≤ m+1 → ∀ x, ∃ z, f x = castRow z

lemma centered {v : Word k} (hv : v.card = m) {f : H → J → ℝ} {B : ℝ}
    (hb : ∀ x j, |f x j| ≤ volume k * (volume k * B))
    (hd : ∀ c, ∃ z, diff vᶜ f c = castRow z) :
    Primitive k m B (center k m f) := by
  have ho (h : m < k) : center k m f 0 = 0 := by simp [center,h]
  have he (c : Params (k-m) H) : ∃ z, diff univ (center k m f) c = castRow z := by
    refine integral_reindex (u := vᶜ) (by rw [card_compl,Fintype.card_fin,hv]) ?_ c
    intro d
    rw [center_diff hv.le]
    exact hd d
  refine ⟨?_,he,ho,fun h => low_integral he (by omega) (fun h₁ => ho (by omega))⟩
  intro x j
  rw [two_mul]
  unfold center
  split
  · exact (abs_sub _ _).trans (add_le_add (hb x j) (hb 0 j))
  · exact (hb x j).trans (le_add_of_nonneg_right ((abs_nonneg _).trans (hb 0 j)))

variable [Fintype H]

theorem recover {a : Word k → Params k H → J → ℤ} {η B : ℝ}
    (hη : 0 ≤ η) (ha : Laws a m η) (hb : 0 ≤ B)
    (hm : ∀ u, u.card ≤ m → ∀ c j, |(a u c j : ℝ)| ≤ B)
    (hs : Small k η) (hk : m ≤ k) :
    ∃ f, Primitive k m B f ∧ pr (fun c => ¬Good a m f c) ≤ volume k * commonCost k * η := by
  obtain ⟨v,_,hv⟩ := exists_subset_card_eq (s := (univ : Word k)) (by simpa using hk)
  obtain ⟨f,hf,hd,he,hz⟩ := individual hη ha hb hm hs.cochain v hv.le
  refine ⟨center k m f,centered hv hf hd,?_⟩
  refine (pr_mono ?_).trans (common_all hη ha hb hm hs hv he hz)
  intro c hc hg
  apply hc
  intro u hu
  rw [face,center_diff hu]
  exact hg u hu

#print axioms recover
end Cyclic.Orders.Moments
end
