import OrdersDropExactFourLift

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Flat
open Module U3.Lifts
variable {p a n d k h r : ℕ} [NeZero p] {A : Finset (Plane p)} {P : Fin d → ZMod p}


omit [NeZero p] in
lemma restore_ev {Ω : Finset (Plane p)} {f : V Ω →ₗ[ℤ] (Fin r → ℤ)}
    (hf : ∀ i, f (errorLift Ω P i) = 0) (o x y : Plane p) (z : Fin d → ℤ) :
    f (residue Ω P o x y z) =
      f (lift Ω o x) + f (lift Ω o y) - (f (lift Ω o o)+f (lift Ω o o)) := by
  simp only [residue,point,ev,map_sub,map_add,map_sum,map_zsmul,hf,smul_zero,sum_const_zero,sub_zero]
  abel

lemma sum_count (B : Band a k h n A P) (hc : Cover (a*n) A P)
    {T : Finset (Plane p)} (hT : T ⊆ A) {o : Plane p}
    (hs : ∀ x ∈ T, U3.Short.Inside ((p:ℝ)/32) (point B.Ω o x))
    {f : V B.Ω →ₗ[ℤ] (Fin r → ℤ)} (hf : ∀ i, f (errorLift B.Ω P i) = 0)
    (hf' : f (axis B.Ω) = 0) :
    let Y := T.image (fun x => f (lift B.Ω o x))
    len (Y+Y) ≤ (2:ℝ)^(a*n)*len A := by
  intro Y
  obtain ⟨U,hU,hu⟩ := hc.1
  have hh (v) (hv : v ∈ Y+Y) : ∃ t ∈ U, ∃ w ∈ valid B.Ω,
      GoodSize B.Ω w ∧ base w = t-(o+o) ∧
      f w = v - (f (lift B.Ω o o)+f (lift B.Ω o o)) := by
    obtain ⟨u,hu',v,hv',rfl⟩ := mem_add.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv'
    obtain ⟨t,ht,ht',z,hz,he⟩ := hu _ (add_mem_add (hT hx) (hT hy))
    exact ⟨t,ht,_,valid_residue _ _ _ _ _ _,good_residue B z hz (hs x hx) (hs y hy),
      base_residue ht' he,restore_ev hf _ _ _ _⟩
  choose! t ht w hw hs' he hh' using hh
  have hi : Set.InjOn t (↑(Y+Y) : Set (Fin r → ℤ)) := by
    intro x hx y hy e
    have h := equal_mod _ _ (hw x hx) (hw y hy) (hs' x hx) (hs' y hy)
      (by rw [he x hx,he y hy,e]) f hf'
    rw [hh' x hx,hh' y hy,sub_left_inj] at h
    exact h
  have hle := (card_le_card_of_injOn t (fun x hx => ht x hx) hi).trans hU
  unfold len
  exact_mod_cast hle

lemma thin (B : Band a k h n A P) (ha : A.Nonempty) (hc : Cover (a*n) A P)
    (hi : Set.InjOn Prod.fst (A : Set (Plane p))) (hn : 2 ≤ n) :
    let c := 100*(a+k+10)
    ∃ (D : Finset (Plane p)) (o : Plane p), D ⊆ B.S ∧
      len A/2^(c*n) ≤ len D ∧
      (∀ x ∈ D, ∀ y ∈ D, ∀ i, |(lift B.Ω o x i:ℝ)-lift B.Ω o y i| ≤ p/32) ∧
      finrank ℤ (vectorSpan ℤ (↑(D.image (lift B.Ω o)) : Set (V B.Ω))) ≤ c*(n+d) := by
  let b := a+k+10
  let E : Fin (d+1) → V B.Ω := Fin.cons (axis B.Ω) (errorLift B.Ω P)
  have hE : ∀ i, E i (.inl false) = 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [E,axis]
    · simp [E,errorLift,lift]
  obtain ⟨r,f,hf,hf',hker⟩ := project E _ hE
  obtain ⟨U,hU,hu,hcell⟩ := choose_cells B.S
  have ht : len A/2^(k*n)/1024 ≤ len U :=
    (div_le_div_of_nonneg_right B.mass (by norm_num)).trans hu
  have hpos := Cube.len_pos ha
  have hne : U.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((by positivity : 0 < len A/2^(k*n)/1024).trans_le ht))
  obtain ⟨o,ho⟩ := hne
  have hsmall := lift_short o ho hcell
    (fun θ hθ _ hx _ hy => B.arc θ hθ _ (hU hx) _ (hU hy))
  let g := fun x => f (lift B.Ω o x)
  have hg : Set.InjOn g (U : Set (Plane p)) := by
    intro x hx y hy he
    apply hi (B.sub (hU hx)) (B.sub (hU hy))
    have he' := hf' (lift B.Ω o x - lift B.Ω o y) (by rw [map_sub,sub_eq_zero];exact he)
    simp only [Pi.sub_apply,lift,sub_eq_zero,Int.natCast_inj] at he'
    exact ZMod.val_injective p he'
  have hsize : len (U.image g) = len U := congrArg Nat.cast (card_image_of_injOn hg)
  have hsum : len (U.image g + U.image g) ≤ 2^(b*n)*len (U.image g) := by
    rw [hsize]
    refine le_trans (sum_count (o:=o) (f:=f) B hc (hU.trans B.sub) ?_ ?_ ?_)
      (cost_doubling hn (Cube.len_nonneg U) ht)
    · exact fun x hx i => by simpa only [point,Pi.sub_apply,Int.cast_sub] using hsmall x hx o ho i
    · intro i
      simpa [E] using hf i.succ
    · simpa [E] using hf 0
  obtain ⟨Y,hY,_,hy,hr⟩ := U3.Denom.weak b n _ ⟨g o,mem_image_of_mem _ ho⟩ hsum
  let D := U.filter fun x => g x ∈ Y
  have he : D.image g = Y := by
    ext y
    constructor
    · rintro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hY h)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  have hD : D ⊆ U := filter_subset _ _
  refine ⟨D,o,hD.trans hU,?_,fun _ hx _ hy => hsmall _ (hD hx) _ (hD hy),?_⟩
  · have hty : len Y ≤ len D := by rw [← he];exact Cube.len_image _ _
    rw [hsize] at hy
    apply le_trans _ (hy.trans hty)
    have hh := cost_doubling (a:=0) hn (Cube.len_nonneg U) ht
    simp only [zero_add,zero_mul,pow_zero,one_mul] at hh
    rw [← div_le_iff₀' (by positivity)] at hh
    apply le_trans _ (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^(34*b*n)))
    rw [div_div,←pow_add]
    apply div_le_div_of_nonneg_left (Cube.len_nonneg _) (by positivity)
    rw [← Nat.add_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by unfold b; omega))
  · have hmap : f '' (↑(D.image (lift B.Ω o)) : Set (V B.Ω)) = (Y : Set (Fin r → ℤ)) := by
      rw [← he,← coe_image,Finset.image_image]
      rfl
    rw [← hmap] at hr
    refine (restore f hr).trans ?_
    have hb : 1 ≤ b := by unfold b; omega
    change 80*b*n + finrank ℤ f.ker ≤ 100*b*(n+d)
    linarith only [Nat.le_mul_of_pos_left d hb,Nat.le_mul_of_pos_left n hb,hker,hn]

#print axioms thin
end Flat
end Cyclic.Orders.NearFour.Exact
end
