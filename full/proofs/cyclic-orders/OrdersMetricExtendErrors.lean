import OrdersMetricGapCut

/-! Adjoin one real coordinate per column. Only the
graph of the integral readout is identified, so no torsion
in the original group is lost. -/
noncomputable section
namespace Cyclic.Orders.Joint.MetricWord
open Finset
open Cube (pr pr_mono)
open NearFour (Formal AxisFamily WordSplit Vec)
open NearFour.PairProof (Tag W Tags other signedWords signed_eval signed_valid signed_length)
open ScaledPair (NearBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l j r s m d p b t e k A C L : ℕ}
variable {G : Type} [AddCommGroup G]
open NearFour.Metric (Close)
open NearFour.Anchor (Z realZ realZ_bound read read_apply)
variable {π : Vec r →+ G} {P : Fin d → G}

section
def relation (P : Fin d → G) : AddSubgroup (G × Vec d) where
  carrier := {x | ∃ w : Z d, read P w = x.1 ∧ realZ w = -x.2}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨w,he,hw⟩ ⟨v,hr,hv⟩
    refine ⟨w+v,by rw [map_add,he,hr];rfl,?_⟩
    rw [map_add,hw,hv,Prod.snd_add,neg_add]
  neg_mem' := by
    rintro x ⟨w,he,hw⟩
    exact ⟨-w,by rw [map_neg,he];rfl,by rw [map_neg,hw];rfl⟩

abbrev Extended (P : Fin d → G) := (G × Vec d) ⧸ relation P

def project (P : Fin d → G) : G × Vec d →+ Extended P :=
  QuotientAddGroup.mk' _

def includeValue (P : Fin d → G) : G →+ Extended P :=
  (project P).comp (AddMonoidHom.inl G (Vec d))

def step (π : Vec r →+ G) (P : Fin d → G) : Vec r × Vec d →+ Extended P :=
  (project P).comp (AddMonoidHom.mk' (fun z => (π z.1,z.2)) (by intro a b;rw [Prod.fst_add,Prod.snd_add,map_add];rfl))

lemma same {x y : G} {v w : Vec d} :
    project P (x,v) = project P (y,w) ↔
      ∃ z : Z d, read P z = x-y ∧ realZ z = w-v := by
  rw [← sub_eq_zero,← map_sub,project,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  change (∃ z : Z d, read P z = x-y ∧ realZ z = -(v-w)) ↔ _
  rw [neg_sub]

lemma includeValue_inj (P : Fin d → G) : Function.Injective (includeValue P) := by
  intro x y he
  obtain ⟨z,hz,hw⟩ := (same (P:=P) (x:=x) (y:=y) (v:=0) (w:=0)).mp he
  have h : z = 0 := by
    funext i
    rw [sub_self] at hw
    have hi : (z i:ℝ) = 0 := congrFun hw i
    exact Int.cast_eq_zero.mp hi
  rw [h,map_zero] at hz
  exact sub_eq_zero.mp hz.symm

#print axioms same
#print axioms includeValue_inj
end

/-! A bounded word and a metric error give one real
error on the product space, with the larger of the two bounds.
The product of the original cover and the new real coordinates
surjects onto the extension. -/
section
theorem push {x : G} (h : NearBox π (2^n) P n x) :
    Close (step π P) (2^n) (includeValue P x) := by
  obtain ⟨y,⟨w,hw,hy⟩,z,hz,he⟩ := h
  refine ⟨(z,realZ w),?_,?_⟩
  · rw [Prod.norm_def]
    exact max_le hz (by exact_mod_cast realZ_bound hw)
  change project P (π z,realZ w) = project P (x,0)
  apply Eq.symm
  refine same.mpr ⟨w,?_,by rw [sub_zero]⟩
  rw [he,sub_sub_cancel,hy,read_apply]
  rfl

variable {V : Type} [AddCommGroup V]

def liftCover (P : Fin d → G) (f : V →+ G) : V × Vec d →+ Extended P :=
  (project P).comp (AddMonoidHom.mk' (fun z => (f z.1,z.2))
    (by intro a b;rw [Prod.fst_add,Prod.snd_add,map_add];rfl))

theorem cover_onto (P : Fin d → G) {f : V →+ G} (hf : Function.Surjective f) :
    Function.Surjective (liftCover P f) := by
  intro g
  obtain ⟨⟨x,y⟩,rfl⟩ := QuotientAddGroup.mk'_surjective (relation P) g
  obtain ⟨z,rfl⟩ := hf x
  exact ⟨(z,y),rfl⟩

#print axioms push
#print axioms cover_onto
end

end Cyclic.Orders.Joint.MetricWord
end
