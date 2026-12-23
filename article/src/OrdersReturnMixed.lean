import OrdersOrderedExtend
import OrdersReturnRank

/-! Joint regularity survives the mixed extension. Each new slice
is a single linear readout on the entire original free input. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Ordered
variable {U : Type} [AddCommGroup U] [Module ℚ U]

theorem fits (s : ℕ) : Fits s := by
  induction s with
  | zero => exact fit_zero
  | succ s ih =>
    refine fit_step (e := extendCost) ?_ ih
    intro l hl H V _ _ _ _ S F hF h
    exact A.extend hl S F hF h

def evaluate (T : H → Row r H U) : (U →ₗ[ℚ] V) →ₗ[ℚ] Row r H (H → V) where
  toFun L z x := L (T x z)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def assemble (M : H → U →ₗ[ℚ] V) : Row r H U →ₗ[ℚ] Row (r+1) H V :=
  LinearMap.pi fun z => (M (z 0)).comp (LinearMap.proj (Fin.tail z))

omit [Fintype H] in
lemma readout_regular {T : H → Row r H U} (hT : Regular n T)
    {G : Row (r+1) H (H → V)} (h : ∀ a, slice G a ∈ (evaluate T).range) :
    Regular n (fun x z => G z x) := by
  choose M hM using h
  have he : (fun x z => G z x) = fun x => assemble M (T x) := by
    funext x z
    have hh := congrFun (congrFun (hM (z 0)) (Fin.tail z)) x
    rw [slice,Fin.cons_self_tail] at hh
    exact hh.symm
  rw [he]
  exact hT.map _

lemma mix (hn : 1 ≤ n) {T : H → Row r H U} (hT : Bottom r n T)
    (N N' N'' : H → U →ₗ[ℚ] V) (u : H) (S : H → Prop)
    (h : eps n ≤ pr (fun y : H × H => S y.1 ∧ D r n (fun z x =>
      (N y.1 + N' y.2 + N'' (u-y.1-y.2)) (T x z)))) :
    ∃ G : H → Row (r+1) H V, Bottom (r+1) (mixedCost*n) G ∧
      eps (mixedCost*n) ≤ pr (fun a => S a ∧ ∀ x z, G x (Fin.cons a z) = N a (T x z)) := by
  have hf (t) (_ : S t) : A r n (evaluate T (N t)) :=
    hT.2.map (LinearMap.pi fun x => (N t).comp (LinearMap.proj x))
  obtain ⟨G,hG,hp,hg⟩ := A.mixed hn u S (evaluate T ∘ N) (evaluate T ∘ N')
    (evaluate T ∘ N'') hf h
  have hr : Submodule.span ℚ ((evaluate T ∘ N) '' {t | S t}) ≤ (evaluate T).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,_,rfl⟩
    exact ⟨N t,rfl⟩
  refine ⟨fun x z => G z x,⟨(readout_regular hT.1 (fun a => hr (hg a))).mono
    (by unfold mixedCost; omega),hG⟩,hp.trans (pr_mono ?_)⟩
  exact fun a ha => ⟨ha.1,fun x z => congrFun (congrFun ha.2 z) x⟩

theorem mixed_bottom (hn : 2 ≤ n) {T : Tab m r H U} (hT : B m r n T)
    (N N' N'' : H → U →ₗ[ℚ] V) (u : H) (S : H → Prop)
    (h : eps n ≤ pr (fun y : Steps m H × H × H => S y.2.1 ∧ D r n (fun z x =>
      (N y.2.1 + N' y.2.2 + N'' (u-y.2.1-y.2.2)) (T y.1 x z)))) :
    ∃ G : Tab m (r+1) H V, (∀ p, Bottom (r+1) (4802*n) (G p)) ∧
      eps (4802*n) ≤ pr (fun q : Steps m H × H =>
        S q.2 ∧ ∀ x z, G q.1 x (Fin.cons q.2 z) = N q.2 (T q.1 x z)) := by
  let P := fun (p : Steps m H) (y : H × H) => S y.1 ∧ D r n
    (fun z x => (N y.1 + N' y.2 + N'' (u-y.1-y.2)) (T p x z))
  let Q p := eps (2*n) ≤ pr (P p)
  have hp : eps (2*n) ≤ pr Q := many P (by omega) h
  have hh (p) : ∃ G : H → Row (r+1) H V, Bottom (r+1) (mixedCost*(2*n)) G ∧
      (Q p → eps (mixedCost*(2*n)) ≤ pr (fun a =>
        S a ∧ ∀ x z, G x (Fin.cons a z) = N a (T p x z))) := by
    by_cases hq : Q p
    · obtain ⟨G,hG,hg⟩ := mix (by omega : 1 ≤ 2*n)
        ((hT.bottom p).mono (by omega)) N N' N'' u S
        (hq.trans (pr_mono fun y hy => ⟨hy.1,hy.2.mono (by omega)⟩))
      exact ⟨G,hG,fun _ => hg⟩
    exact ⟨0,Bottom.zero,fun h => (hq h).elim⟩
  choose G hG hg using hh
  refine ⟨G,fun p => (hG p).mono (by unfold mixedCost; omega),?_⟩
  rw [show 4802*n = 2*n+mixedCost*(2*n) by unfold mixedCost; omega]
  exact join Q (fun p a => S a ∧ ∀ x z, G p x (Fin.cons a z) = N a (T p x z)) hp hg

#print axioms fits
#print axioms mixed_bottom
end Cyclic.Orders.Return
end
