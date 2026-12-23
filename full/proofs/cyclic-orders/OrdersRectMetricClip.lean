import OrdersRectMetricTrial
import OrdersOrderedMetricShort

/-! A projection by x-tag representatives. This acts by the same
operator on every tail coordinate. On the common observation space
it removes every tag, and its bit cost is just one subtraction. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Sharp Records Coefficients Short
open Cube (values)
open scoped Classical
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V] {d e n r L l : ℕ}

lemma range_regular (k : H → Idx l) (v : Idx l → V) :
    Regular (l+l+l) (fun y => v (k y)) := by
  let f := pairDecode (l := l+l) (j := l) le_rfl
  let g := pairDecode (l := l) (j := l) le_rfl
  refine ⟨fun i => v (g (f i).1).1 + v (g (f i).1).2 - v (f i).2,fun a b => ?_⟩
  obtain ⟨j,hj⟩ := pair_surj (l := l) (j := l) le_rfl (k a,k b)
  obtain ⟨i,hi⟩ := pair_surj (l := l+l) (j := l) le_rfl (j,k (a+b))
  refine ⟨i,?_⟩
  simp only [f,g,hi,hj]

structure RowOK (r n L : ℕ) (F : H → Row r H (Q d)) : Prop where
  base : Bottom r n F
  short : ShortX L n F
  small : ∀ y z, SmallVec (2^L) (F y z)

lemma RowOK.mono {F : H → Row r H (Q d)} (h : RowOK r n L F) {K : ℕ}
    (hn : n ≤ l) (hL : L ≤ K) : RowOK r l K F :=
  ⟨h.base.mono hn,h.short.mono hn hL,fun y z => (h.small y z).bits_mono hL⟩

lemma code_row {m : ℕ} {F : Tab m r H (Q d)} (h : Coefficients.Code m r n L F)
    (p : Fin m → H) : RowOK r n L (F p) :=
  ⟨h.1.bottom p,h.2.1 p,h.2.2 p⟩

def clip (w : H → H) : (H → Q d) →ₗ[ℚ] (H → Q d) :=
  LinearMap.pi fun x => (LinearMap.proj x : (H → Q d) →ₗ[ℚ] Q d) - (LinearMap.proj (w x) : (H → Q d) →ₗ[ℚ] Q d)

variable [Fintype H]

lemma anchor {F : H → Row r H (Q d)} (hf : RowOK r n L F)
    {Y : H → Q e} (U : Q e →ₗ[ℚ] Row r H (Q d)) (hF : ∀ i, F i = U (Y i))
    (hY : Regular n Y) (hy : ∀ i, SmallVec (2^L) (Y i)) (he : e ≤ L)
    (R : Forms (Q e)) (hR : rangeSize (values Y) R ≤ (2:ℝ)^l) :
    ∃ G : H → Q e, (∀ x, G x ∈ R.dualCoannihilator) ∧
      (∀ x, SmallVec (2^(L+L+1)) (G x)) ∧
      RowOK r (n+(l+l+l)) (L+L+1) (fun y => U (G y)) ∧
      BottomErr r l ((fun y => U (G y)) - F) := by
  have hl : levels (evaluation (values Y) R) ≤ 2^l := by
    unfold rangeSize at hR
    exact_mod_cast hR
  obtain ⟨j,hj⟩ := encoding hl
  let a (x : H) : values Y := ⟨Y x,Cube.value_mem Y x⟩
  let k := fun x => j (a x)
  obtain ⟨v,hv⟩ := rep k
  let w := v ∘ k
  let G := fun x => Y x - Y (w x)
  have hg (x : H) : U (G x) = F x - F (w x) := by unfold G; rw [hF,hF,map_sub]
  have hr : Regular (n+(l+l+l)) G := hY.sub (range_regular k (Y ∘ v))
  have hs (x : H) : SmallVec (2^(L+L+1)) (G x) := small_sub (hy _) (hy _)
  refine ⟨G,?_,hs,⟨⟨hr.map U,?_⟩,⟨e,by omega,G,U,hr,hs,fun _ => rfl⟩,?_⟩,?_⟩
  · intro x
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    have hxy : evaluation (values Y) R (a x) = evaluation (values Y) R (a (w x)) :=
      hj _ _ (hv x).symm
    rw [show G x = Y x - Y (w x) from rfl,map_sub,sub_eq_zero]
    exact (form_equality _ _).mp hxy φ hφ
  · have h : (fun z y => U (G y) z) = fun z => clip w (fun y => F y z) := by
      funext z y
      rw [hg]
      rfl
    rw [h]
    exact (hf.base.2.map (clip w)).mono (by omega)
  · intro x z
    rw [hg,Pi.sub_apply]
    exact small_sub (hf.small _ _) (hf.small _ _)
  · refine ⟨fun i => -F (v i),k,?_⟩
    have hh : (fun z y => ((fun y => U (G y)) - F) y z - (-F (v (k y))) z) =
        (0 : Row r H (H → Q d)) := by
      funext z y
      simp only [Pi.sub_apply,Pi.neg_apply,hg,w,Function.comp_apply,Pi.zero_apply]
      abel
    rw [hh]
    exact D.zero

#print axioms anchor
end Cyclic.Orders.Rect.Metric
end
