import OrdersLowerClock
import SharpPartnersClockCancel

noncomputable section
namespace Cyclic.Orders.Nil.Lower.Joining
open Balance MeasureTheory Filter Topology
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Sharp.Obstruction.Joining (compact_cancel)

open Period (H tick tick_mul)
variable {d e m r : ℕ} {G : Model d} {J : Model e}
variable {F : (model m r).Readout} {B : (H J).Readout}
variable {π : G.Hom (model m r)} {ψ : G.Hom (H J)}

lemma tick_equiv {x y : Vec (Period.dim J)} (h : (H J).EquivMod x y) :
    (tick J x : UnitAddCircle) = (tick J y : UnitAddCircle) := by
  obtain ⟨a,ha,rfl⟩ := Model.equiv_iff.mp h
  obtain ⟨n,hn⟩ := Period.tick_int J ha
  have hz : (tick J a : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨n,by rw [hn,zsmul_eq_mul,mul_one]⟩
  rw [tick_mul,AddCircle.coe_add,hz,add_zero]

def clock (J : Model e) : (H J).Space → UnitAddCircle :=
  Quotient.lift (fun x : (H J).Point => (tick J x : UnitAddCircle))
    (fun _ _ h => tick_equiv (J := J) (QuotientGroup.leftRel_apply.mp h))

lemma clock_project (J : Model e) (x : Vec (Period.dim J)) :
    clock J ((H J).project x) = (tick J x : UnitAddCircle) := rfl

lemma clock_continuous (J : Model e) : Continuous (clock J) :=
  (QuotientGroup.isQuotientMap_mk (H J).lattice).continuous_iff.mpr
    ((AddCircle.continuous_mk' (1:ℝ)).comp (Period.smooth_tick J).continuous)

def κ (ψ : G.Hom (H J)) : G.Space → UnitAddCircle := clock J ∘ ψ.induced

lemma κ_project (ψ : G.Hom (H J)) (x : Vec d) :
    κ ψ (G.project x) = (tick J (ψ.toFun x) : UnitAddCircle) := rfl

lemma κ_continuous (hψ : Continuous ψ.toFun) : Continuous (κ ψ) :=
  (clock_continuous J).comp (ψ.continuous_induced hψ)

lemma κ_left {v : Vec d} (hv : tick J (ψ.toFun v) = 0) (x : G.Space) :
    κ ψ (G.leftAction v x) = κ ψ x := by
  obtain ⟨a,rfl⟩ := G.project_surjective x
  rw [G.leftAction_project,κ_project,κ_project,ψ.mul,tick_mul,hv,zero_add]

def representative (t : UnitAddCircle) := (AddCircle.equivIco 1 0 t).val

lemma representative_κ (ψ : G.Hom (H J)) (x : Vec d) :
    representative (κ ψ (G.project x)) = Int.fract (tick J (ψ.toFun x)) := by
  rw [κ_project,representative]
  simpa only [div_one,mul_one] using!
    AddCircle.coe_equivIco_mk_apply (1:ℝ) (tick J (ψ.toFun x))

lemma mixed_clock_flip (hf : Pure m r F) (hb : LocalTest J B)
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) {t : UnitAddCircle} {v : Vec d}
    (hv : π.toFun v = Lower.center m r (1/2)) (ht : tick J (ψ.toFun v) = 0)
    (ha : atTime J (representative t) (ψ.toFun v) = 0) (x : G.Space) (hx : κ ψ x = t) :
    mixed F B hπ hψ (G.leftAction v x) = -mixed F B hπ hψ x := by
  obtain ⟨a,rfl⟩ := G.project_surjective x
  rw [← hx,representative_κ] at ha
  rw [G.leftAction_project,mixed_project,π.mul,ψ.mul,hv,hb _ _ ht ha,
    ← Model.leftAction_project,hf,e_half,neg_one_mul,neg_mul,mixed_project]

/-- The translation may depend on the clock. The competitor is fixed
only on the selected fibre, and the target changes sign there. -/
theorem mixed_clock_zero (hf : Pure m r F) (hb : LocalTest J B)
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun)
    (hv : ∀ t c : ℝ, ∃ v, π.toFun v = Lower.center m r c ∧ tick J (ψ.toFun v) = 0 ∧
      atTime J t (ψ.toFun v) = 0) :
    (∫ x, mixed F B hπ hψ x ∂G.haar) = 0 := by
  apply compact_cancel (mixed F B hπ hψ).continuous (κ_continuous hψ)
  intro t
  obtain ⟨v,hv,ht,ha⟩ := hv (representative t) (1/2)
  exact ⟨G.leftAction v,G.continuous_leftAction v,G.haar_invariant v,
    κ_left ht,mixed_clock_flip hf hb hπ hψ hv ht ha⟩

#print axioms clock_continuous
#print axioms representative_κ
#print axioms mixed_clock_zero

end Cyclic.Orders.Nil.Lower.Joining
end
