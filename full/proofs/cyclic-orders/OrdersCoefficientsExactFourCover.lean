import OrdersCoefficientsExactFourEnergy

/-! The graph extension is used at constant radius. For sums and
differences, the horizontal value and a defect index give the two
desired covers on the same set with no extra progression generators. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Spectral
open Finset Gowers Counting Denom.Exact
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {p n d k L : ℕ} [NeZero p] {V : Type} [AddCommGroup V]

def boxBalls (k : ℕ) (U : Fin d → V) : Balls V where
  near t x := ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ t * 2^k) ∧ x = ev U z
  zero _ := ⟨0,fun _ => by simp,by simp [ev]⟩
  inv := by
    rintro t x ⟨z,hz,rfl⟩
    exact ⟨-z,fun i => by simpa using hz i,by simp [ev]⟩
  mono := by
    rintro t u x h ⟨z,hz,rfl⟩
    exact ⟨z,fun i => (hz i).trans (Nat.mul_le_mul_right _ h),rfl⟩
  triangle := by
    rintro t u x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨z+w,fun i => ?_,?_⟩
    · rw [Pi.add_apply,add_mul]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hz _) (hw _))
    · simp only [ev,Pi.add_apply,add_smul,sum_add_distrib]

lemma box_out {U : Fin d → V} {x : V} (h : (boxBalls k U).near 416 x)
    (hk : k+9 ≤ L) : IBox L U x := by
  obtain ⟨z,hz,rfl⟩ := h
  have hb : 416*2^k ≤ 2^L := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide) hk)
    rw [pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  exact ⟨z,fun i => (hz i).trans hb,rfl⟩

lemma quad_input (U : Fin d → ZMod p) (D : ZMod p → Prop) (ξ : ZMod p → ZMod p)
    (h : eps n ≤ Cube.pr (matchBox D ξ U k)) :
    eps n * size (ZMod p)^3 ≤ num ((boxBalls k U).inQuad D ξ) := by
  rw [Cube.le_pr,size_prod,size_prod,← pow_two,← pow_succ'] at h
  refine h.trans (num_inj (fun q => ((q.2.1,q.2.1+q.1),(q.2.2,q.2.2+q.1))) ?_ ?_)
  · rintro ⟨a,x,z⟩ ⟨⟨⟨hx,hx'⟩,hz,hz'⟩,c,hc,he⟩
    refine ⟨hx,hx',hz,hz',by dsimp; abel,c,fun i => ?_,he⟩
    rw [one_mul]
    exact hc _
  · rintro ⟨a,x,z⟩ ⟨b,y,t⟩ _ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,hx⟩,rfl,_⟩ := he
    rw [add_left_cancel hx]

omit [AddCommGroup V] in
lemma index_bound (h : n ≤ L) (g : ZMod p × Ordered.Idx n → ZMod p × V) :
    (univ.image g).card ≤ p*2^L := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,ZMod.card,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

lemma cover_both {U : Fin d → V} {S : ZMod p → Prop} {ξ F : ZMod p → V}
    (he : ∀ a, S a → F a = ξ a) (R : Ordered.Idx n → ZMod p × ZMod p)
    (h : ∀ a b, ∃ i, (boxBalls k U).near 416
      (Cube.defect F a b - Cube.defect F (R i).1 (R i).2))
    (hn : n ≤ L) (hk : k+9 ≤ L) : GraphCover L S ξ U := by
  let e := fun i => Cube.defect F (R i).1 (R i).2
  let plus := fun a : ZMod p × Ordered.Idx n => (a.1,F a.1 + e a.2)
  let minus := fun a : ZMod p × Ordered.Idx n => (a.1,F a.1 - e a.2)
  have hg : ∀ v ∈ graph S ξ, ∃ a, v = (a,F a) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact ⟨a,by rw [he _ (mem_filter.mp ha).2]⟩
  constructor
  · refine ⟨_,index_bound hn plus,?_⟩
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    obtain ⟨a,rfl⟩ := hg _ hu
    obtain ⟨b,rfl⟩ := hg _ hv
    obtain ⟨i,hi⟩ := h a b
    refine ⟨_,mem_image_of_mem plus (mem_univ (a+b,i)),rfl,?_⟩
    change IBox L U (F a + F b - (F (a+b)+e i))
    rw [sub_add_eq_sub_sub]
    exact box_out hi hk
  · refine ⟨_,index_bound hn minus,?_⟩
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
    obtain ⟨a,rfl⟩ := hg _ hu
    obtain ⟨b,rfl⟩ := hg _ hv
    obtain ⟨i,hi⟩ := h (a-b) b
    refine ⟨_,mem_image_of_mem minus (mem_univ (a-b,i)),rfl,?_⟩
    change IBox L U (F a - F b - (F (a-b)-e i))
    have hh := box_out ((boxBalls k U).inv hi) hk
    convert hh using 1
    simp only [Cube.defect,sub_add_cancel,e]
    abel

theorem extract (U : Fin d → ZMod p) (D : ZMod p → Prop) (ξ : ZMod p → ZMod p)
    (hn : 1 ≤ n) (h : eps n ≤ Cube.pr (matchBox D ξ U k))
    (hl : 600*n ≤ L) (hk : k+9 ≤ L) :
    ∃ S, (∀ x, S x → D x) ∧ eps L ≤ Cube.pr S ∧ GraphCover L S ξ U := by
  obtain ⟨F,_,hp,R,hR⟩ := Ordered.Graph.model _ _ _ hn (quad_input U D ξ h)
  exact ⟨_,fun _ hx => hx.1,(eps_le (by omega : 6*n ≤ L)).trans hp,
    cover_both (fun _ hx => hx.2) R hR hl hk⟩

#print axioms extract
end Cyclic.Orders.NearFour.Exact.Spectral
end
