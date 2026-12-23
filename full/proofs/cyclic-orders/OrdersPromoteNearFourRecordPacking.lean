import OrdersCoefficientsNearFourRecord

/-! A low information record covers half the law with few classes
on each horizontal fibre. The class labels are actual sample points. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric.Record
open Finset Balls
open scoped Classical
set_option autoImplicit false
variable {I H V α : Type} [Fintype I] [AddCommGroup H] [Fintype H]
    [AddCommGroup V] [Fintype α]
  {B : Balls V} {π : V →+ H} {X : I → V} {t J : ℕ}

lemma separated (B : Balls V) (X : I → V) (t : ℕ) (D : I → Prop) :
    ∃ T : Finset I, (∀ i ∈ T, D i) ∧ B.apart T X t ∧
      ∀ x, D x → ∃ y ∈ T, B.near t (X x-X y) := by
  let W := univ.filter D
  let U := W.powerset.filter (fun T => B.apart T X t)
  obtain ⟨T,hT,hmax⟩ := exists_max_image U Finset.card ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Balls.apart]⟩⟩
  obtain ⟨ht,ha⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp ht
  refine ⟨T,fun _ h => (mem_filter.mp (hsub h)).2,ha,?_⟩
  intro x hx
  by_contra! hn
  have hne : x ∉ T := fun h => hn x h (by rw [sub_self]; exact B.zero _)
  have hi : insert x T ∈ U := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset (mem_filter.mpr ⟨mem_univ _,hx⟩) hsub),?_⟩
    intro a ha' b hb' hab
    rcases mem_insert.mp ha' with rfl|h1 <;> rcases mem_insert.mp hb' with rfl|h2
    · rfl
    · exact (hn _ h2 hab).elim
    · exact (hn _ h1 (B.symm hab)).elim
    exact ha a h1 b h2 hab
  have := hmax _ hi
  rw [card_insert_of_notMem hne] at this
  omega

lemma classes (hπ : B.reads π) {p : Law I} {k : I → Law α}
    (hr : B.record p X t k) {b : ℝ} (hb : Real.exp b ≤ (2:ℝ)^J)
    (D : I → Prop) (hd : ∀ i, D i → 0 < p.mass i ∧ p.fibreCost k (π ∘ X) i ≤ b)
    (hD : 1/2 ≤ p.probability D) :
    ∃ (Y : Type) (_ : Fintype Y) (f : I → Y), Fintype.card Y ≤ Fintype.card H*2^J ∧
      ∀ i j, D i → D j → f i = f j → B.near (t+t) (X i-X j) := by
  obtain ⟨T,hT,ha,hcov⟩ := separated B X t D
  have hcount (y : H) : (T.filter (fun i => (π ∘ X) i = y)).card ≤ 2^J := by
    let S := T.filter (fun i => (π ∘ X) i = y)
    by_cases hS : S.Nonempty
    · obtain ⟨a,ha'⟩ := hS
      let v := fun i => X a - X i
      have hs : B.apart S v (0+0+t) := by
        intro i hi j hj hij
        simp only [v,zero_add,sub_sub_sub_cancel_left] at hij
        exact ha i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (B.symm hij)
      have hv (i) (hi : i ∈ S) : π (v i) = 0 := by
        rw [show v i = _ from rfl,map_sub,sub_eq_zero]
        exact (mem_filter.mp ha').2.trans (mem_filter.mp hi).2.symm
      have he := B.local_packing p X π k 0 t v S hπ hr hs hv (X a) b D hd
      have hh : S.filter (fun i => B.hit X 0 v D i (X a)) = S := by
        apply filter_true_of_mem
        intro i hi
        refine ⟨i,hT i (mem_filter.mp hi).1,?_⟩
        rw [show v i = _ from rfl,add_sub_cancel,sub_self]
        exact B.zero _
      rw [hh] at he
      exact_mod_cast he.trans hb
    simpa only [show T.filter _ = ∅ from not_nonempty_iff_eq_empty.mp hS,card_empty] using
      (Nat.zero_le (2^J))
  have ht : T.card ≤ Fintype.card H * 2^J := by
    have hm : Set.MapsTo (π ∘ X) (T : Set I) (univ : Finset H) := fun _ _ => mem_univ _
    rw [card_eq_sum_card_fiberwise hm]
    exact (sum_le_sum (s := univ) (fun y _ => hcount y)).trans_eq (by simp)
  obtain ⟨a,_,ha'⟩ := (p.map_support (Law.eventVar D) true).mp (by
    rw [Law.event_mass]; linarith)
  obtain ⟨z,hz,_⟩ := hcov a (by simpa [Law.eventVar] using ha')
  have hex (i : I) : ∃ y : T, D i → B.near t (X i - X y) := by
    by_cases h : D i
    · obtain ⟨y,hy,he⟩ := hcov i h
      exact ⟨⟨y,hy⟩, fun _ => he⟩
    exact ⟨⟨z,hz⟩,fun hi => (h hi).elim⟩
  choose f hf using hex
  refine ⟨T,inferInstance,f,by rwa [Fintype.card_coe],?_⟩
  intro i j hi hj he
  have hu := hf i hi
  rw [he] at hu
  exact B.join hu (B.symm (hf j hj))

theorem pack (hπ : B.reads π) (hi : Function.Injective (π ∘ X))
    (μ : Law I) (m : ℕ) {b : ℝ} (hb : 0 < b) (hJ : Real.exp (2*b) ≤ (2:ℝ)^J)
    (h : B.value μ X m t < μ.H+b) :
    ∃ (D : Tree I m → Prop) (Y : Type) (_ : Fintype Y) (f : Tree I m → Y),
      1/2 ≤ (powerLaw μ m).probability D ∧ Fintype.card Y ≤ Fintype.card H*2^J ∧
        ∀ i j, D i → D j → f i = f j → B.near (t+t) (walk X m i - walk X m j) := by
  obtain ⟨α,inst,k,hk,hc⟩ := B.record_low _ _ _ h
  let p := powerLaw μ m
  let Y := π ∘ walk X m
  have h₁ : μ.H ≤ p.ent Y := by
    unfold Y
    rw [walk_map]
    exact ent_walk _ _ hi m
  let D := fun i => 0 < p.mass i ∧ p.fibreCost k Y i ≤ 2*b
  have hD : 1/2 ≤ p.probability D := by
    refine p.many_small _ _ (by positivity) (p.fibre_nonneg _ _ (B.pin_record _ _ _ _ _ hπ hk)) ?_
    have h₂ := p.fibre_bound k Y
    change p.IC k < _ at hc
    linarith
  obtain ⟨Z,iz,f,hf,hg⟩ := classes hπ hk hJ D (fun _ hi => hi) hD
  exact ⟨D,Z,iz,f,hD,hf,hg⟩

#print axioms pack
end Cyclic.Orders.NearFour.Metric.Record
end
