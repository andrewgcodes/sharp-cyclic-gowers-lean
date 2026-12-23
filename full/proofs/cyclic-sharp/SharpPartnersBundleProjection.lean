import SharpPartnersBundleGroup
import SharpNetworkDiscreteProjection

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal Matrix
namespace Cyclic.Sharp
set_option autoImplicit false
namespace Bundle
variable {k r n : ℕ} {G : Type} [AddCommGroup G] {τ : Z k →+ G}

/-- Pass from a general bundle to an integer-labelled extension. -/
def projection (τ : Z k →+ G) (g : G →+ Z r) (P : Matrix (Fin r) (Fin k) ℤ)
    (hg : ∀ z, g (τ z) = P *ᵥ z) : Bundle τ →+ Ext P :=
  AddMonoidHom.mk' (fun x => Ext.mk P x.base (g x.label)) (by
    intro x y
    apply Ext.ext
    · rfl
    simp only [Ext.mk_label,add_label,map_sub,map_add,hg,Ext.add_label,Ext.mk_base])

/-- A homomorphism killing τ descends without the horizontal coordinate. -/
def direct (τ : Z k →+ G) (g : G →+ Z r) (hg : ∀ z, g (τ z) = 0) :
    Bundle τ →+ Z r :=
  AddMonoidHom.mk' (fun x => g x.label) (by
    intro x y
    rw [add_label,map_sub,map_add,hg,sub_zero])

variable (τ) (g : G →+ Z r) (P : Matrix (Fin r) (Fin k) ℤ)
    (hg : ∀ z, g (τ z) = P *ᵥ z) (hz : ∀ z, g (τ z) = 0)

@[simp] lemma projection_mk (a : Torus k) (b : G) :
    projection τ g P hg (mk τ a b) = Ext.mk P a (g b) := rfl

@[simp] lemma projection_base (x : Bundle τ) : (projection τ g P hg x).base = x.base := rfl
@[simp] lemma projection_label (x : Bundle τ) : (projection τ g P hg x).label = g x.label := rfl
@[simp] lemma direct_mk (a : Torus k) (b : G) : direct τ g hz (mk τ a b) = g b := rfl

lemma projection_lift (a : Fin k → ℝ) (b : G) :
    projection τ g P hg (lift τ (a,b)) = Ext.lift P (a,g b) := by
  apply Ext.ext <;> simp [hg]

lemma direct_lift (a : Fin k → ℝ) (b : G) : direct τ g hz (lift τ (a,b)) = g b := by
  change g (lift τ (a,b)).label = _
  rw [lift_label,map_sub,hz,sub_zero]

lemma projection_surjective (hs : Function.Surjective g) :
    Function.Surjective (projection τ g P hg) := by
  intro x
  obtain ⟨b,hb⟩ := hs x.label
  exact ⟨mk τ x.base b,by rw [projection_mk,hb,Ext.mk_eta]⟩

lemma direct_surjective (hs : Function.Surjective g) : Function.Surjective (direct τ g hz) := by
  intro x
  obtain ⟨b,rfl⟩ := hs x
  exact ⟨mk τ 0 b,rfl⟩

variable [MeasurableSpace G]

lemma measurable_projection (h : Measurable g) : Measurable (projection τ g P hg) :=
  Ext.mk_meas (measurable_base τ) (h.comp (measurable_label τ))

lemma measurable_direct (h : Measurable g) : Measurable (direct τ g hz) :=
  h.comp (measurable_label τ)

variable [MeasurableAdd₂ G] [MeasurableNeg G] {m : Measure G} [SFinite m]
    [m.IsAddLeftInvariant] {σ : Measure (Bundle τ)}

lemma projection_ac (ha : σ ≪ μ τ m) (h : Measurable g) (hs : Function.Surjective g) :
    σ.map (projection τ g P hg) ≪ Ext.μ P := by
  let f := projection τ g P hg
  have hf := measurable_projection τ g P hg h
  let _ : ((μ τ m).map f).IsAddLeftInvariant :=
    isAddLeftInvariant_map f.toAddHom hf (projection_surjective τ g P hg hs)
  have hne : Ext.μ P ≠ 0 := by
    change (haar k).prod (Measure.count (α := Z r)) ≠ 0
    intro he
    have hh := congrArg (fun u : Measure (Torus k × Z r) =>
      u (Set.univ ×ˢ ({0} : Set (Z r)))) he
    simp [Measure.prod_prod] at hh
  exact (ha.map hf).trans (absolutelyContinuous_of_isAddLeftInvariant _ _ hne)

#print axioms projection_surjective
#print axioms projection_ac
#print axioms direct_lift

end Bundle
end Cyclic.Sharp
end
