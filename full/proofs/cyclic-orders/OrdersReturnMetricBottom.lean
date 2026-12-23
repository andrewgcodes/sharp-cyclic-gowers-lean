import OrdersReturnMetricMix

/-! Transpose one new variable at a fixed prefix. The original short
free input works for all new chain slices with one common readout. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Sharp Ordered Coefficients
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k L d t : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

variable {U : Type} [AddCommGroup U] [Module ℚ U]

def good (C : Balls V) (n : ℕ) (T : H → Row r H U)
    (M M' M'' : H → U →ₗ[ℚ] V) (u : H) (S : H → Prop) (y : H × H) :=
  S y.1 ∧ ∃ g : Row r H (H → V), D r n g ∧
    ∀ z x, C.near n ((M y.1 + M' y.2 + M'' (u-y.1-y.2)) (T x z) - g z x)

omit [Fintype H] in
lemma short_assembly {T : H → Row r H U} (hs : ShortX L n T)
    {G : Row (r+1) H (H → V)} (h : ∀ a, slice G a ∈ (evaluate T).range)
    (hl : n ≤ l) : ShortX L l (fun x z => G z x) := by
  choose M hM using h
  obtain ⟨d,hd,Y,J,hY,hy,hJ⟩ := hs
  refine ⟨d,hd,Y,(assemble M).comp J,hY.mono hl,hy,fun x => ?_⟩
  rw [LinearMap.comp_apply,← hJ x]
  funext z
  have hh := congrFun (congrFun (hM (z 0)) (Fin.tail z)) x
  rw [slice,Fin.cons_self_tail] at hh
  exact hh.symm

theorem mixed_point (C : Balls V) (hn : 1 ≤ n) {T : H → Row r H U}
    (hT : Bottom r n T) (hs : ShortX L n T)
    (M M' M'' : H → U →ₗ[ℚ] V) (u : H) (S : H → Prop)
    (h : eps n ≤ pr (good C n T M M' M'' u S))
    (P : Finset V) (hP : ∀ a, S a → ∀ x z, M a (T x z) ∈ P) :
    ∃ G : H → Row (r+1) H V,
      Base (r+1) (mixedCost*n) L (C.near (mixedCost*n)) G ∧
      eps (mixedCost*n) ≤ pr (fun a => S a ∧ ∀ x z, G x (Fin.cons a z) = M a (T x z)) ∧
      ∀ x z, G x z ∈ alphabet P 1 := by
  have hf (t) (_ : S t) : A r n (evaluate T (M t)) :=
    hT.2.map (LinearMap.pi fun x => (M t).comp (LinearMap.proj x))
  have hh : eps n ≤ pr (fun y : H × H => S y.1 ∧ tag (pointBalls H C) r n
      (evaluate T (M y.1) + evaluate T (M' y.2) + evaluate T (M'' (u-y.1-y.2)))) := by
    apply h.trans (pr_mono ?_)
    exact fun y hy => ⟨hy.1,lineError.tag_of hy.2 le_rfl (fun _ => id)⟩
  obtain ⟨G,hG,hp,hg⟩ := mixed (pointBalls H C) hn u S
    (evaluate T ∘ M) (evaluate T ∘ M') (evaluate T ∘ M'') hf hh
  have hr (a) : slice G a ∈ (evaluate T).range := by
    obtain ⟨p,q,b,_,_,_,he⟩ := hg a
    exact ⟨M p-M q+M b,by rw [he,map_add,map_sub]; rfl⟩
  refine ⟨fun x z => G z x,⟨short_assembly hs hr (by unfold mixedCost; omega),hG⟩,
    hp.trans (pr_mono ?_),?_⟩
  · exact fun a ha => ⟨ha.1,fun x z => congrFun (congrFun ha.2 z) x⟩
  · intro x z
    obtain ⟨p,q,b,h₁,h₂,h₃,he⟩ := hg (z 0)
    have h' := congrFun (congrFun he (Fin.tail z)) x
    simp only [slice,Fin.cons_self_tail,Pi.sub_apply,Pi.add_apply] at h'
    change G z x ∈ alphabet P 1
    rw [h']
    exact alphabet_step (hP p h₁ x _) (hP q h₂ x _) (hP b h₃ x _)

theorem bottoms (C : Balls V) (hn : 2 ≤ n) {T : Tab m r H U}
    (hT : B m r n T) (hs : ∀ p, ShortX L n (T p))
    (M M' M'' : H → U →ₗ[ℚ] V) (u : H) (S : H → Prop)
    (h : eps n ≤ pr (fun y : Steps m H × H × H => good C n (T y.1) M M' M'' u S y.2))
    (P : Finset V) (hP : ∀ p a x z, S a → M a (T p x z) ∈ P) :
    ∃ G : Tab m (r+1) H V, (∀ p, Base (r+1) (4802*n) L (C.near (4802*n)) (G p)) ∧
      eps (4802*n) ≤ pr (fun q : Steps m H × H =>
        S q.2 ∧ ∀ x z, G q.1 x (Fin.cons q.2 z) = M q.2 (T q.1 x z)) ∧
      ∀ p x z, G p x z ∈ alphabet P 1 := by
  let Q p := eps (2*n) ≤ pr (good C n (T p) M M' M'' u S)
  have hp : eps (2*n) ≤ pr Q := many (fun p => good C n (T p) M M' M'' u S) (by omega) h
  have hx (p) (hq : Q p) :
      eps (2*n) ≤ pr (good C (2*n) (T p) M M' M'' u S) := by
    refine hq.trans (pr_mono ?_)
    rintro _ ⟨ha,g,hg,he⟩
    exact ⟨ha,g,hg.mono (by omega),fun z x => C.mono (by omega) (he z x)⟩
  have ht (p) : ShortX L (2*n) (T p) := by
    obtain ⟨d,hd,Y,J,hY,hy,hJ⟩ := hs p
    exact ⟨d,hd,Y,J,hY.mono (by omega),hy,hJ⟩
  choose! G hG hg hmem using fun p (hq : Q p) =>
    mixed_point C (by omega : 1 ≤ 2*n) ((hT.bottom p).mono (by omega)) (ht p)
      M M' M'' u S (hx p hq) P (fun a ha x z => hP p a x z ha)
  obtain ⟨p₀,h₀⟩ := Cube.pr_exists ((eps_pos _).trans_le hp)
  let v p := if Q p then p else p₀
  have hv (p) : Q (v p) := by unfold v; split <;> assumption
  refine ⟨fun p => G (v p),fun p => ?_,?_,fun p => hmem _ (hv p)⟩
  · have hh : mixedCost*(2*n) ≤ 4802*n := by unfold mixedCost; omega
    obtain ⟨⟨d,hd,Y,J,hY,hy,hJ⟩,hc⟩ := hG _ (hv p)
    exact ⟨⟨d,hd,Y,J,hY.mono hh,hy,hJ⟩,(chain_bounds (pointBalls H C) _).mono hc hh⟩
  · rw [show 4802*n = 2*n+mixedCost*(2*n) by unfold mixedCost; omega]
    refine join Q (fun p a => S a ∧ ∀ x z, G (v p) x (Fin.cons a z) = M a (T p x z)) hp ?_
    intro p hq
    rw [show v p = p from if_pos hq]
    exact hg p hq

#print axioms mixed_point
#print axioms bottoms
end Cyclic.Orders.Return.Metric
end
