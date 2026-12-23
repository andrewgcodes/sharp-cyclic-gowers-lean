import OrdersCoordFactors
import OrdersPartnersKL

/-! Loss of divergence under a coset observation. Uniform mass of each
observed fibre follows by translation. An injection of pairs supplies
the cardinality inequality for two subgroups. -/
noncomputable section
namespace Cyclic.Orders.Root
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {A : Type} [AddCommGroup A] [Fintype A]

def loss (ν : Law A) (K : AddSubgroup A) : ℝ :=
  ν.KL (Law.unif _) - divAt ν (Law.unif _) (coset K)

lemma loss_nonneg (ν : Law A) (K : AddSubgroup A) : 0 ≤ loss ν K :=
  sub_nonneg.mpr (divAt_le (sublaw_unif ν) _)

lemma loss_mono (ν : Law A) {K L : AddSubgroup A} (h : K ≤ L) : loss ν K ≤ loss ν L :=
  sub_le_sub_left (divAt_mono (sublaw_unif ν) (coset_mono h)) _

def fibreEquiv (K : AddSubgroup A) (x : A) : {y : A // coset K y = coset K x} ≃ K where
  toFun y := ⟨y.val-x,coset_eq.mp y.property⟩
  invFun k := ⟨k.val+x,coset_eq.mpr (by simp)⟩
  left_inv y := Subtype.ext (sub_add_cancel _ _)
  right_inv k := Subtype.ext (add_sub_cancel_right _ _)

lemma coset_mass (K : AddSubgroup A) (x : A) :
    ((Law.unif A).map (coset K)).mass (coset K x) =
      (Fintype.card K:ℝ) * (Fintype.card A : ℝ)⁻¹ := by
  have h : (univ.filter (fun y => coset K y = coset K x)).card = Fintype.card K :=
    (Fintype.card_subtype _).symm.trans (Fintype.card_congr (fibreEquiv K x))
  rw [Law.mass_map]
  change (∑ y, if coset K y = coset K x then (Fintype.card A : ℝ)⁻¹ else 0) = _
  rw [← sum_filter,sum_const,nsmul_eq_mul,h]

lemma loss_eq (ν : Law A) (K : AddSubgroup A) :
    loss ν K = Real.log (Fintype.card K) + ν.ent (coset K) - ν.H := by
  rw [loss,Law.KL_unif,divAt,Law.KL,Law.avg_map]
  simp only [coset_mass,Law.avg_const,Real.log_mul (by positivity : (Fintype.card K:ℝ) ≠ 0)
    (by positivity : (Fintype.card A:ℝ)⁻¹ ≠ 0),Real.log_inv,Law.ent]
  ring

lemma loss_top (ν : Law A) : loss ν ⊤ = ν.KL (Law.unif _) := by
  have he : ν.ent (coset (⊤ : AddSubgroup A)) = 0 := by
    apply le_antisymm _ (ν.ent_nonneg _)
    have hh : determines (fun _ : A => ()) (coset (⊤ : AddSubgroup A)) :=
      fun _ _ _ => coset_eq.mpr (by simp)
    exact (ν.ent_le hh).trans ((ν.ent_card _).trans_eq (by simp))
  rw [loss_eq,he,add_zero,Law.KL_unif]
  simp

lemma loss_bot (ν : Law A) : loss ν ⊥ = 0 := by
  have he : ν.ent (coset (⊥ : AddSubgroup A)) = ν.H := by
    rw [← ν.ent_id]
    exact ν.ent_eq fun x y => by simp [coset_eq,sub_eq_zero]
  rw [loss_eq,he]
  simp

lemma subgroup_card (K L : AddSubgroup A) :
    Fintype.card ↥(K ⊔ L) * Fintype.card ↥(K ⊓ L) ≤ Fintype.card K * Fintype.card L := by
  have h (x : ↥(K ⊔ L)) : ∃ k : K, ∃ l : L, k.val+l.val = x.val := by
    obtain ⟨k,hk,l,hl,he⟩ := AddSubgroup.mem_sup.mp x.property
    exact ⟨⟨k,hk⟩,⟨l,hl⟩,he⟩
  choose k l e using h
  let f : ↥(K ⊔ L) × ↥(K ⊓ L) → K × L := fun p =>
    (⟨(k p.1).val+p.2.val,K.add_mem (k _).property p.2.property.1⟩,
     ⟨(l p.1).val-p.2.val,L.sub_mem (l _).property p.2.property.2⟩)
  rw [← Fintype.card_prod,← Fintype.card_prod]
  apply Fintype.card_le_of_injective f
  have recover (x : ↥(K ⊔ L)) (y : ↥(K ⊓ L)) :
      (f (x,y)).1.val + (f (x,y)).2.val = x.val := by
    dsimp [f]
    rw [← e x]
    abel
  rintro ⟨x,y⟩ ⟨u,v⟩ hxy
  have he : x = u := Subtype.ext (by rw [← recover x y,← recover u v,hxy])
  subst u
  have h1 := congrArg (fun p : K × L => p.1.val) hxy
  exact Prod.ext rfl (Subtype.ext (add_left_cancel (show (k x).val+y.val = (k x).val+v.val from h1)))

#print axioms loss_eq
#print axioms subgroup_card
end Cyclic.Orders.Root
