import OrdersPartnersExactFourGrowth

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fresh
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open scoped Pointwise Real
open U3Network Denom.Exact
open Cube (len)
variable {p d R h a n m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

variable [NeZero p] {A : Finset (Plane p)} {X Y : Law (Plane p)}

def vertical (P : Fin d → ZMod p) := fun i => ((0,P i) : Plane p)

omit [NeZero p] in
lemma vertical_eq (P : Fin d → ZMod p) (z : Fin d → ℤ) :
    ev (vertical P) z = (0,ev P z) := by
  ext <;> simp [ev,vertical,Prod.fst_sum,Prod.snd_sum]

lemma separated (hg : Set.InjOn Prod.fst (A : Set (Plane p))) (hx : U3Network.On A X)
    {P : Fin d → ZMod p} (hy : Supported Y (Mask.box (vertical P) R)) :
    (X.conv Y).H = X.H + Y.H := by
  let D := univ.filter fun z : Plane p => z.1 = 0
  have hd : U3Network.On D Y := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := hy z hz
    exact mem_filter.mpr ⟨mem_univ _,by rw [vertical_eq]⟩
  let f := fun z : ↥A × ↥D => z.1.val + z.2.val
  have hfi : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    change x.val + u.val = y.val + v.val at he
    have ht : x = y := by
      apply Subtype.ext
      apply hg x.property y.property
      have h' := congrArg Prod.fst he
      simpa only [Prod.fst_add,add_zero,(mem_filter.mp u.property).2,(mem_filter.mp v.property).2] using h'
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  have heq : (hx.restrict.prod hd.restrict).map f = X.conv Y := by
    conv_rhs => rw [← hx.recover,← hd.recover]
    apply Law.avg_ext
    intro h
    simp [f]
  rw [← heq,Law.H_map_inj _ _ hfi,Law.prod_H,hx.entropy,hd.entropy]

lemma on_dif (hx : U3Network.On A X) (hy : U3Network.On A Y) : U3Network.On (A-A) (X.dif Y) := by
  intro t ht
  have hh : X.dif Y = (X.prod Y).map (fun z => z.1-z.2) := by
    apply Law.avg_ext
    intro f
    simp
  rw [hh] at ht
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := (Law.map_support _ _ _).mp ht
  rw [Law.prod_mass] at hxy
  exact sub_mem_sub (hx _ (pos_of_mul_pos_left hxy (Y.nn _)))
    (hy _ (pos_of_mul_pos_right hxy (X.nn _)))

#print axioms separated

lemma cover_entropy {D : Finset (Plane p)} {P : Fin d → ZMod p}
    (hn : 2 ≤ n) (ha : A.Nonempty) (hc : Covered (a*n) (2^(a*n)*A.card) D P)
    (hx : U3Network.On D X) :
    let Z := paint (vertical P) (width a n d)
    (X.conv Z).H ≤ Real.log (len A) + Z.H + ↑(rate a*n) := by
  intro Z
  obtain ⟨T,hT,hc⟩ := hc
  have hf (x : Plane p) : ∃ y, 0 < X.mass x →
      y ∈ T ∧ Mask.box (vertical P) (2^(a*n)) (x-y) := by
    by_cases h : 0 < X.mass x
    · obtain ⟨y,hy,he,z,hz,hz'⟩ := hc x (hx x h)
      refine ⟨y,fun _ => ⟨hy,z,hz,?_⟩⟩
      rw [vertical_eq]
      exact Prod.ext (sub_eq_zero.mpr he.symm) hz'
    exact ⟨0,fun hp => (h hp).elim⟩
  choose f hf using hf
  let K := fun i => Z.conv (X.post f i)
  have he : X.conv Z = (X.map f).bind K := by
    rw [Law.conv_comm]
    apply Law.avg_ext
    intro g
    simp only [K,Law.avg_conv,Law.avg_bind]
    rw [Law.avg_swap (X.map f)]
    exact congrArg Z.avg (funext fun z => by simpa only [Law.bind_post] using
      (Law.avg_bind (X.map f) (X.post f) (fun x => g (z+x))))
  have hy : U3Network.On T (X.map f) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := (X.map_support f i).mp hi
    exact (hf x hx).1
  have ht (i : Plane p) (hi : 0 < (X.map f).mass i) : (K i).H ≤ Z.H + 1 := by
    let Y := (X.post f i).map (fun x => x-i)
    have hs : Supported Y (Mask.box (vertical P) (2^(a*n))) := by
      intro y h
      obtain ⟨x,hx,rfl⟩ := ((X.post f i).map_support _ y).mp h
      obtain ⟨he',hp⟩ := X.post_support f hi hx
      rw [← he']
      exact (hf x hp).2
    have heq : (K i).map (fun x => x-i) = Z.conv Y := by
      apply Law.avg_ext
      intro g
      simp only [K,Y,Law.avg_map,Law.avg_conv,add_sub_assoc]
    have hH : Z.cost Y ≤ 1 := small_shift a n d _ Y hs
    rw [Law.cost,← heq,Law.H_map_inj _ _ (fun _ _ e => sub_left_injective e)] at hH
    linarith
  have hi : (X.map f).H ≤ Real.log (len A) + ↑(a*n) := by
    have hta : T.Nonempty := by
      by_contra hnot
      have hz : (∑ i, (X.map f).mass i) = 0 :=
        sum_eq_zero fun i _ => hy.out (fun hi => hnot ⟨i,hi⟩)
      rw [Law.total] at hz
      exact one_ne_zero hz
    have hl : len T ≤ 2^(a*n)*len A := by unfold len; exact_mod_cast hT
    have hlog := Real.log_le_log (Cube.len_pos hta) hl
    rw [Real.log_mul (by positivity) (Cube.len_pos ha).ne',Real.log_pow] at hlog
    have hh := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (a*n)) (show Real.log 2 ≤ 1 by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    exact hy.bound.trans (by linarith only [hh,hlog])
  have hh := ((X.map f).IC_le K).trans hi
  have hb : (↑(a*n) : ℝ) + 1 ≤ ↑(rate a*n) := by
    exact_mod_cast (show a*n+1 ≤ rate a*n by unfold rate; rw [add_mul,add_mul]; omega)
  rw [Law.IC] at hh
  rw [he]
  linarith only [hh,(X.map f).avg_of_le ht,hb]

#print axioms cover_entropy

end Cyclic.Orders.NearFour.Exact.Fresh
end
