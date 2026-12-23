import OrdersRectMetricMixed

/-! One appended output list pays for the original box and exactly
four totals. The first correction acts only on a pure tag error. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Sharp Coefficients Denom.Exact
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {m r n d e L t k l K : ℕ} {T : Tab m r H (Q d)} {A : Finset V}
  {S : H → Prop} {M : H → Mat d V} {C : Balls V}
  (g : Drop.Metric.Controls C A t n L T S M)
  {u : H} {s : Samples H} {W : Fin k → V} {P : Fin e → V}

omit [Module ℚ V] in
lemma append_sources (hp : ∀ i, Uses L A (P i)) (hw : ∀ i, Uses L A (W i)) :
    ∀ i, Uses L A (Fin.append P W i) := by
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hp i
  | right i => rw [Fin.append_right]; exact hw i

lemma charge_of (h : ∀ v, Thick C t (RBox L (g.W u)) v → Near C t K W v) :
    Charge g K W u := by
  intro a b c hp hsum i
  apply h
  rw [← hsum]
  exact g.rem a b c hp i

theorem pay (u : H) (s : Samples H) (hL : 2 ≤ L) (hK : L ≤ K)
    (hp : ∀ i, Uses L A (P i)) (he : e ≤ L) :
    ∃ k ≤ 5*L, ∃ W : Fin k → V, (∀ i, Uses L A (W i)) ∧
    (∀ v, Thick C t (RBox L P) v → Near C t K W v) ∧
    Charge g K W u ∧ Charge g K W (u+s.1.1) ∧
    Charge g K W (u+s.2.1.1) ∧ Charge g K W (u+s.2.2.1) := by
  let W₀ := g.W u
  let W₁ := g.W (u+s.1.1)
  let W₂ := g.W (u+s.2.1.1)
  let W₃ := g.W (u+s.2.2.1)
  let W₄ := Fin.append W₂ W₃
  let W₅ := Fin.append W₁ W₄
  let W₆ := Fin.append W₀ W₅
  have hk := g.dim
  refine ⟨_,?_,Fin.append P W₆,append_sources hp
    (append_sources (g.sources _) (append_sources (g.sources _)
      (append_sources (g.sources _) (g.sources _)))),?_,
      charge_of g ?_,charge_of g ?_,charge_of g ?_,charge_of g ?_⟩
  · omega
  · exact fun _ h => ((Near.of_thick (by omega) h).left W₆).mono hK
  · exact fun _ h => (((Near.of_thick (by omega) h).left W₅).right P).mono hK
  · exact fun _ h => ((((Near.of_thick (by omega) h).left W₄).right W₀).right P).mono hK
  · exact fun _ h =>
      (((((Near.of_thick (by omega) h).left W₃).right W₁).right W₀).right P).mono hK
  · exact fun _ h =>
      (((((Near.of_thick (by omega) h).right W₂).right W₁).right W₀).right P).mono hK

lemma cols (a : H) (u : H) (s : Samples H) : Columns (L+L+1) A (N₁ g u s a) :=
  fun i => (g.cols a i).sub (g.cols1 _ i)

lemma restore_first {a : H} (ha : active g u s a) {G : Tab m r H (Q d)}
    (he : E m r l (T-G)) :
    E m r (n+l) (fun p x z => M a (T p x z) - N₁ g u s a (G p x z)) := by
  have hk : (g.C1 a).ker ≤ (j₁ g u s a).ker := g.ker1 a s.1.2 (u-a-s.1.2) ha.2
  obtain ⟨J,hJ⟩ := factor hk
  have h := ((g.cheap1 a).map J).add (he.map (N₁ g u s a))
  refine Eq.mp (congrArg (E m r (n+l)) ?_) h
  funext p x z
  simp only [N₁,LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply,map_sub,hJ]
  abel

lemma fit {F : H → Tab m r H V} (h : Eq5 C A t n L F P T S M)
    (hw : ∀ v, Thick C t (RBox L P) v → Near C t K W v)
    {a : H} (ha : active g u s a) {G : Tab m r H (Q d)} (he : E m r l (T-G)) :
    Err m r (n+(n+l)) (Near C t K W) (F a - fun p x z => N₁ g u s a (G p x z)) := by
  obtain ⟨Y,hY,hY'⟩ := h.fit a ha.1
  refine ⟨_,hY.add (restore_first g ha he),fun p x z => ?_⟩
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [add_comm (Y p x z),←sub_sub,sub_sub_sub_cancel_right]
  exact hw _ (hY' p x z)

#print axioms pay
#print axioms fit
end Cyclic.Orders.Rect.Metric
end
