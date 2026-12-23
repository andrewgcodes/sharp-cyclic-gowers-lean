import OrdersRectCount
import OrdersRectDefs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Observation on the rows of the bottom table. We keep whole functions
of the tail as vectors. Every finite span below is a rational span. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Cube Sharp Sharp.Select Partners Ordered Records Finset
open scoped Classical Pointwise
set_option autoImplicit false

variable {H U V W I J X Y : Type} [AddCommGroup H] [Fintype H]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [Fintype X] [Nonempty X] {n l : ℕ}

def proj (S : Submodule ℚ U) : U →ₗ[ℚ] U := S.subtype.comp S.subtype.leftInverse

lemma proj_mem (S : Submodule ℚ U) (x : U) : proj S x ∈ S := (S.subtype.leftInverse x).property

lemma proj_eq (S : Submodule ℚ U) {x : U} (hx : x ∈ S) : proj S x = x := by
  change S.subtype (S.subtype.leftInverse (S.subtype ⟨x,hx⟩)) = x
  rw [LinearMap.leftInverse_apply_of_inj S.ker_subtype]
  rfl

lemma factor {C : U →ₗ[ℚ] W} {M : U →ₗ[ℚ] V} (h : C.ker ≤ M.ker) :
    ∃ L : W →ₗ[ℚ] V, ∀ x, L (C x) = M x := by
  obtain ⟨S,hS⟩ := C.rangeRestrict.exists_rightInverse_of_surjective C.range_rangeRestrict
  refine ⟨(M.comp S).comp C.range.subtype.leftInverse,fun x => ?_⟩
  change M (S (C.range.subtype.leftInverse (C.range.subtype (C.rangeRestrict x)))) = M x
  rw [LinearMap.leftInverse_apply_of_inj C.range.ker_subtype]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply LinearMap.mem_ker.mp
  apply h
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact congrArg (fun y : C.range => y.val) (LinearMap.ext_iff.mp hS (C.rangeRestrict x))

omit [Nonempty X] in
lemma encoding {F : X → Y} (h : levels F ≤ 2^l) :
    ∃ (k : X → Idx l), ∀ x y, k x = k y → F x = F y := by
  let S := univ.image F
  have hs : Fintype.card S ≤ 2^l := by rwa [Fintype.card_coe]
  let j : S → Idx l := Fin.castLE hs ∘ Fintype.equivFin S
  have hj : Function.Injective j := (Fin.castLE_injective _).comp (Fintype.equivFin S).injective
  exact ⟨fun x => j ⟨F x,mem_image_of_mem _ (mem_univ x)⟩,
    fun _ _ e => congrArg (fun z : S => z.val) (hj e)⟩

omit [Fintype X] in
lemma rep (k : X → Idx l) : ∃ f : Idx l → X, ∀ x, k (f (k x)) = k x := by
  exact ⟨Function.invFun k,fun x => Function.invFun_eq ⟨x,rfl⟩⟩

lemma joint_bound (S : Finset U) (A B : Forms U) :
    rangeSize S (A ⊔ B) ≤ rangeSize S A * rangeSize S B := by
  let g := fun x : S => (evaluation S A x, evaluation S B x)
  have h : levels (evaluation S (A ⊔ B)) ≤ levels g := by
    apply levels_le
    intro x y he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hA : A ≤ equalizer x.val y.val := fun f hf => (form_equality S A).mp h₁ f hf
    have hB : B ≤ equalizer x.val y.val := fun f hf => (form_equality S B).mp h₂ f hf
    exact (form_equality S _).mpr fun _ hf => sup_le hA hB hf
  let : DecidableEq ((Module.Dual ℚ U → ℚ) × (Module.Dual ℚ U → ℚ)) :=
    fun a b => Classical.propDecidable (a = b)
  have hs : univ.image g ⊆ (univ.image (evaluation S A)) ×ˢ (univ.image (evaluation S B)) := by
    apply image_subset_iff.mpr
    intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  unfold rangeSize
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  exact h.trans (by simpa [levels] using card_le_card hs)

def fibres (F : X → U) (k : X → Idx l) : Submodule ℚ U :=
  Submodule.span ℚ (Set.range (fun i : {p : X × X // k p.1 = k p.2} =>
    F i.val.1 - F i.val.2))

omit [Nonempty X] in
lemma fibres_small (F : X → U) (k : X → Idx l) :
    rangeSize (values F) (fibres F k).dualAnnihilator ≤ (2:ℝ)^l := by
  have pick (s : values F) : ∃ x, F x = s.val := by
    obtain ⟨x,_,hx⟩ := mem_image.mp s.property
    exact ⟨x,hx⟩
  choose a ha using pick
  have h : levels (evaluation (values F) (fibres F k).dualAnnihilator) ≤
      levels (fun s => k (a s)) := by
    apply levels_le
    intro s t e
    apply (form_equality _ _).mpr
    intro f hf
    rw [← ha s,← ha t,←sub_eq_zero,←map_sub]
    apply (Submodule.mem_dualAnnihilator _).mp hf
    exact Submodule.subset_span ⟨⟨(a s,a t),e⟩,rfl⟩
  have hh : levels (fun s => k (a s)) ≤ 2^l :=
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  unfold rangeSize
  exact_mod_cast h.trans hh

omit [Module ℚ U] in
lemma doubles {F : H → U} (h : Regular l F) :
    len (values F + values F) ≤ (2:ℝ)^l * len (values F) := by
  obtain ⟨P,hP⟩ := h
  have hs : values F + values F ⊆ values P + values F := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi⟩ := hP a b
    exact mem_add.mpr ⟨_,value_mem P i,_,value_mem F (a+b),(sub_eq_iff_eq_add.mp hi).symm⟩
  have hp : len (values P) ≤ (2:ℝ)^l := by
    have hp' : (values P).card ≤ 2^l := card_image_le.trans (by simp [Ordered.Idx])
    unfold len
    exact_mod_cast hp'
  exact (len_mono hs).trans ((len_add _ _).trans (mul_le_mul_of_nonneg_right hp (len_nonneg _)))

def cost : ℕ := 3*10^12

lemma observe (F : H → U) (hn : 1 ≤ n) (hF : Regular n F)
    (A : I → Forms U) (B : J → Forms U)
    (ha : ∀ i, rangeSize (values F) (A i) ≤ (2:ℝ)^n)
    (hb : ∀ j, rangeSize (values F) (B j) ≤ (2:ℝ)^n)
    (e : X ≃ I × J) (P : X → Prop) (hp : eps n ≤ pr P) :
    ∃ W : Forms U, rangeSize (values F) W ≤ (2:ℝ)^(cost*n) ∧
      eps (cost*n) ≤ pr (fun x => P x ∧ A (e x).1 ⊓ B (e x).2 ≤ W) := by
  have hk : (2:ℝ) ≤ 2^n := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  let K := (2:ℝ)^n
  have hK : 0 < K := by unfold K; positivity
  have he : 1 / K ≤ ((Law.unif I).prod (Law.unif J)).probability (fun z => P (e.symm z)) := by
    rw [uniform_product]
    exact hp.trans_eq (reparam e.symm P).symm
  obtain ⟨W,hW,hp'⟩ := rational_intersection (values F) ⟨_,value_mem F 0⟩ K hk (doubles hF)
    (Law.unif I) (Law.unif J) _ he A B ha hb
  rw [show (10:ℝ)^12 = ↑(10^12 : ℕ) by norm_num, Real.exp_nat_mul,Real.exp_log hK] at hW
  rw [uniform_product,Real.exp_neg,show (3:ℝ)*10^12 = ↑(3*10^12 : ℕ) by norm_num,
    Real.exp_nat_mul,Real.exp_log hK,← one_div] at hp'
  refine ⟨W,hW.trans ?_,?_⟩
  · rw [Nat.mul_comm cost,pow_mul]
    exact pow_le_pow_right₀ (by linarith : 1 ≤ K) (by unfold cost; omega)
  · rw [eps,Nat.mul_comm cost,pow_mul]
    refine hp'.trans_eq ?_
    change pr (fun z => P (e.symm z) ∧ A z.1 ⊓ B z.2 ≤ W) = _
    rw [← reparam e (fun z => P (e.symm z) ∧ A z.1 ⊓ B z.2 ≤ W)]
    simp only [Equiv.symm_apply_apply]

#print axioms observe
end Cyclic.Orders.Rect
end
