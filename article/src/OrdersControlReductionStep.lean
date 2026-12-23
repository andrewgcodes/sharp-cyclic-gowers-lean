import OrdersControlOmit
import SharpControlAxisHit

/-!
# Resonant descent for a prime-period polynomial cycle

The model and map depend only on the given character. Passing to its
primitive row costs a fixed lower bound on the prime. Every integer
sample of the projected sequence is preserved by the descent.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sharp.Vertical (pairing)
set_option autoImplicit false
variable {d : ℕ} {G : Model d}

def BasisChange.hom (F : BasisChange G) : F.model.Hom G where
  toFun := F.encode
  mul := F.encode_op
  level k x hx := by
    have hl : G.level k x := hx
    intro i hi
    have h := F.encode_diff (k := k) (x := x) (y := 0) hl i hi.le
    rw [F.encode_zero,Pi.zero_apply,sub_zero,sub_zero] at h
    exact h.trans (F.direct.level hl i hi)
  lattice _ := F.encode_integral

def Demote.hom {i : Fin d} (hr : ReducedLaw G i) (hf : First G i) (hi : 2 ≤ G.w i) :
    (Demote.model hr hf hi).Hom G where
  toFun := id
  mul _ _ := rfl
  level _ _ hx j hj := hx _ ((wt_le j).trans_lt hj)
  lattice _ hx := hx

def Omit.hom {H : Model (d+1)} {i : Fin (d+1)} (hi : H.w i = 1) :
    (Omit.model hi).Hom H where
  toFun := put i
  mul := put_mul hi
  level k x hx j hj := by
    by_cases e : j = i
    · subst j;exact put_self _
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq e
    rw [put_at]
    exact hx b hj
  lattice _ := put_int

lemma axis_reduction {i : Fin d} (hr : ReducedLaw G i) (hf : First G i) :
    ∃ (e : ℕ) (H : Model e) (π : H.Hom G), H.step = G.step ∧ cost H < cost G ∧ Continuous π.toFun ∧
      ∀ (p : ℕ) (g : Cycle G p), curveGrading.deg (G.w i - 1) (fun n => g.path n i) →
        ∃ g' : Cycle H p, ∀ n, π.toFun (g'.path n) = g.path n := by
  by_cases hi : 2 ≤ G.w i
  · refine ⟨d,_,Demote.hom hr hf hi,rfl,Demote.cost_lt hr hf hi,continuous_id,fun p g hg => ?_⟩
    obtain ⟨g',he⟩ := Demote.reduce hr hf hi g hg
    exact ⟨g',congrFun he⟩
  have hw : G.w i = 1 := by have := G.positive i;omega
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    exact ⟨d,_,Omit.hom hw,rfl,Omit.cost_lt hw,Omit.put_continuous i,fun _ => Omit.reduce hw⟩

/-- One resonant coordinate in the adapted model. At this stage the
only arithmetic input is integrality of its primitive test scaled by p. -/
theorem Adapted.descend {L : Test G} (A : Adapted L)
    (h : ReducedLaw A.frame.model A.i) :
    ∃ (e : ℕ) (H : Model e) (π : H.Hom G),
      H.step = G.step ∧ cost H < cost G ∧ Continuous π.toFun ∧
      ∀ (p : ℕ), Nat.Prime p → A.c.natAbs < p → ∀ g : Cycle G p,
        (∃ z : ℤ, (p:ℝ) * h.test.value (A.frame.changeCycle g).path = z) →
        L.hit g.path → ∃ g' : Cycle H p,
          ∀ n : ℤ, G.EquivMod (g.path n) (π.toFun (g'.path n)) := by
  have hf : First A.frame.model A.i := fun j hj => A.first j (hj.trans A.weight)
  obtain ⟨e,H,ρ,hstep,hd,hc,hr⟩ := axis_reduction h hf
  let π : H.Hom G :=
    ⟨A.frame.hom.toFun ∘ ρ.toFun,
      fun x y => by simp only [Function.comp_apply,ρ.mul,A.frame.hom.mul],
      fun k x hx => A.frame.hom.level k _ (ρ.level k x hx),
      fun x hx => A.frame.hom.lattice _ (ρ.lattice x hx)⟩
  refine ⟨e,H,π,hstep,hd,A.frame.encode_continuous.comp hc,?_⟩
  intro p hp hlt g hperiod hhit
  obtain ⟨z,hz⟩ := hperiod
  change (p:ℝ) * pairing (Pi.single A.i 1)
    (lead (A.frame.model.w A.i) (A.frame.changeCycle g).path) = _ at hz
  rw [axis_pair] at hz
  unfold Test.hit at hhit
  rw [A.leading] at hhit
  have hint := Sharp.Balance.coprime_cancel A.ne hp hlt ⟨z,hz⟩ hhit
  obtain ⟨g₁,he,hb⟩ := (A.frame.changeCycle g).correct A.i hint
  obtain ⟨g',h'⟩ := hr p g₁ hb
  refine ⟨g',fun n => ?_⟩
  change G.EquivMod _ (A.frame.encode (ρ.toFun _))
  rw [h']
  have ht := A.frame.equiv.mp (he n)
  change G.EquivMod (A.frame.encode (A.frame.decode (g.path n))) _ at ht
  rwa [A.frame.encode_decode] at ht

#print axioms axis_reduction
#print axioms Adapted.descend
end Cyclic.Orders.Nil.Balance
