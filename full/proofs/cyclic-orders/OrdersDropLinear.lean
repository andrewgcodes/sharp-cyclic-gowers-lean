import OrdersDropDefs
import OrdersNetworkDropMax

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {U V Z : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup Z] [Module ℚ Z]

lemma innerInverse (f : U →ₗ[ℚ] V) :
    ∃ g : V →ₗ[ℚ] U, ∀ x, f (g (f x)) = f x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨g,hg⟩ := s.exists_extend
  refine ⟨g,fun x => ?_⟩
  have h : g (f x) = s (f.rangeRestrict x) := LinearMap.congr_fun hg (f.rangeRestrict x)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

lemma splitThree (M : U →ₗ[ℚ] V) (W : Submodule ℚ V) (A B C : U →ₗ[ℚ] Z)
    (h : ∀ x, A x = 0 → B x = 0 → C x = 0 → M x ∈ W) :
    ∃ J K L : U →ₗ[ℚ] V, A.ker ≤ J.ker ∧ B.ker ≤ K.ker ∧ C.ker ≤ L.ker ∧
      ∀ x, (M-J-K-L) x ∈ W := by
  let D := A.prod (B.prod C)
  obtain ⟨g,hg⟩ := innerInverse D
  let f := M.comp g
  let u : Z →ₗ[ℚ] Z × Z × Z := LinearMap.inl ℚ Z (Z × Z)
  let v := (LinearMap.inr ℚ Z (Z × Z)).comp (LinearMap.inl ℚ Z Z)
  let w := (LinearMap.inr ℚ Z (Z × Z)).comp (LinearMap.inr ℚ Z Z)
  refine ⟨(f.comp u).comp A,(f.comp v).comp B,(f.comp w).comp C,
    LinearMap.ker_le_ker_comp _ _,LinearMap.ker_le_ker_comp _ _,LinearMap.ker_le_ker_comp _ _,?_⟩
  intro x
  have hz : D (x - g (D x)) = 0 := by rw [map_sub,hg,sub_self]
  have hh := h (x-g (D x)) (congrArg Prod.fst hz)
    (congrArg (fun t => t.2.1) hz) (congrArg (fun t => t.2.2) hz)
  have he : u (A x) + v (B x) + w (C x) = D x := by
    simp [D,u,v,w]
  rw [map_sub,show M (g (D x)) = f (D x) from rfl,← he,map_add,map_add] at hh
  simpa only [LinearMap.sub_apply,LinearMap.comp_apply,sub_add_eq_sub_sub] using hh

lemma isolate (A B C : Submodule ℚ V) :
    ∃ J : V →ₗ[ℚ] V, (∀ x ∈ B, J x = 0) ∧ (∀ x ∈ C, J x = 0) ∧
      ∀ x ∈ A, x - J x ∈ A ⊓ (B ⊔ C) := by
  let D := B ⊔ C
  let f := D.mkQ.comp A.subtype
  obtain ⟨g,hg⟩ := innerInverse f
  let J := A.subtype.comp (g.comp D.mkQ)
  have hk : ∀ x ∈ D, J x = 0 := by
    intro x hx
    change A.subtype (g (D.mkQ x)) = 0
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero,map_zero]
  refine ⟨J,fun x hx => hk x ((show B ≤ D from le_sup_left) hx),
    fun x hx => hk x ((show C ≤ D from le_sup_right) hx),fun x hx => ?_⟩
  refine ⟨A.sub_mem hx (g (D.mkQ x)).property, (Submodule.Quotient.mk_eq_zero D).mp ?_⟩
  change D.mkQ (x - J x) = 0
  rw [map_sub,sub_eq_zero]
  exact (hg ⟨x,hx⟩).symm

variable [FiniteDimensional ℚ V]

lemma composeCost (f g : V →ₗ[ℚ] V) :
    finrank ℚ (LinearMap.range (LinearMap.id - g.comp f)) ≤
      finrank ℚ (LinearMap.range (LinearMap.id - f)) + finrank ℚ (LinearMap.range (LinearMap.id - g)) := by
  let A := LinearMap.range (LinearMap.id - f)
  let B := LinearMap.range (LinearMap.id - g)
  have h : LinearMap.range (LinearMap.id - g.comp f) ≤ A ⊔ B := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨x-f x,⟨x,rfl⟩,f x - g (f x),⟨f x,rfl⟩,sub_add_sub_cancel _ _ _⟩
  exact (Submodule.finrank_mono h).trans ((Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq A B))

lemma liftQ (W : Submodule ℚ V) :
    ∃ s : (V ⧸ W) →ₗ[ℚ] V,
      finrank ℚ (LinearMap.range (LinearMap.id - s.comp W.mkQ)) ≤ finrank ℚ W := by
  obtain ⟨s,hs⟩ := W.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  refine ⟨s,Submodule.finrank_mono ?_⟩
  rintro _ ⟨x,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero W).mp
  change W.mkQ (x - s (W.mkQ x)) = 0
  rw [map_sub,sub_eq_zero]
  exact (LinearMap.congr_fun hs _).symm

lemma dropProject (W A B C : Submodule ℚ V) (s : (V ⧸ W) →ₗ[ℚ] V) :
    ∃ (J : V →ₗ[ℚ] V) (R : Submodule ℚ V),
      finrank ℚ R ≤ defect (A.map W.mkQ) (B.map W.mkQ) (C.map W.mkQ) ∧
      (∀ x ∈ B, J x = 0) ∧ (∀ x ∈ C, J x = 0) ∧
      ∀ x ∈ A, (s.comp W.mkQ - J) x ∈ R := by
  obtain ⟨j,hB,hC,hA⟩ := isolate (A.map W.mkQ) (B.map W.mkQ) (C.map W.mkQ)
  refine ⟨s.comp (j.comp W.mkQ),(A.map W.mkQ ⊓ (B.map W.mkQ ⊔ C.map W.mkQ)).map s,
    Submodule.finrank_map_le _ _,?_,?_,fun x hx => ?_⟩
  · intro x hx
    simp only [LinearMap.comp_apply,hB _ ⟨x,hx,rfl⟩,map_zero]
  · intro x hx
    simp only [LinearMap.comp_apply,hC _ ⟨x,hx,rfl⟩,map_zero]
  · exact ⟨_,hA _ ⟨x,hx,rfl⟩,map_sub _ _ _⟩

end Cyclic.Orders.Drop
end
