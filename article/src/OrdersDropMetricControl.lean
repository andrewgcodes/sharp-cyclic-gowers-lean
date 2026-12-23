import OrdersDropMetricAnchor
import OrdersCoefficientsUses

noncomputable section
namespace Cyclic.Orders.Drop.Metric
open Finset Module Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
open Short Records

variable {H V : Type} [AddCommGroup V] [Module ℚ V] {d e m r a t n k : ℕ}
  {B : Balls V} {A : Finset V} {T : Tab m r H (X d)} {P : Fin e → V}

def test (a : ℕ) := (a^5)^5
def anchor (a : ℕ) := 3*(test a)^30+2
def charge (a t : ℕ) := 3*(a*(a*t))

lemma test_ge (a : ℕ) : a ≤ test a :=
  (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans (Nat.le_self_pow (by decide : 5 ≠ 0) _)
lemma anchor_ge (a : ℕ) : test a ≤ anchor a := by
  have h : test a ≤ (test a)^30 := Nat.le_self_pow (by decide) _
  unfold anchor
  omega

structure Cert (B : Balls V) (t a n : ℕ) (P : Fin e → V)
    (T : Tab m r H (X d)) (M : Mat d V) where
  R : Forms (X d)
  C : Mat d (X d)
  small : ShortForms (2^(a^5)) R
  cheap : E m r n (readout T C)
  ker : C.ker = R.dualCoannihilator
  checks : ∀ z ∈ R.dualCoannihilator, SmallVec (2^(test a)) z →
    Thick B (a*(a*t)) (RBox ((test a)^30) P) (M z)

lemma certify (hB : Lift.Stable B) (ha : 2 ≤ a) (hd : d ≤ a)
    (D : Mat d V) (G : Tab m r H (X d)) (he : E m r n (T-G))
    (hg : ∀ p x z, SmallVec (2^a) (G p x z))
    (hx : ∀ p x z, Thick B (a*t) (RBox a P) (D (G p x z))) :
    Nonempty (Cert B t a n P T D) := by
  let v := fun w : (Fin m → H) × H × (Fin r → H) => G w.1 w.2.1 w.2.2
  let S := Submodule.span ℚ (Set.range v)
  have hS : S.dualAnnihilator.dualCoannihilator = S := Subspace.dualAnnihilator_dualCoannihilator_eq
  have hR := small_perp ha hd v (fun _ => hg _ _ _)
  have h5 : a ≤ a^5 := Nat.le_self_pow (by decide) _
  obtain ⟨J,hj,hj',_⟩ := Short.projection (ha.trans h5) (hd.trans h5) hR
  let C := (LinearMap.id : Mat d (X d)) - J
  have hk : C.ker = S.dualAnnihilator.dualCoannihilator := by
    ext z
    rw [LinearMap.mem_ker,show C = _ from rfl,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
    exact ⟨fun h => h.symm ▸ hj z,fun h => (hj' _ h).symm⟩
  refine ⟨⟨S.dualAnnihilator,C,hR,?_,hk,?_⟩⟩
  · convert he.map C using 1
    funext p x z
    have hz : C (G p x z) = 0 := by
      rw [←LinearMap.mem_ker,hk,hS]
      exact Submodule.subset_span (Set.mem_range_self (f:=v) (p,x,z))
    simp only [readout,Pi.sub_apply,map_sub,hz,sub_zero]
  · intro z hz hs
    rw [hS] at hz
    have hl := test_ge a
    have hu : a ≤ (test a)^6 := hl.trans (Nat.le_self_pow (by decide) _)
    exact (span_thick hB (ha.trans hl) (hd.trans hl) v
      (fun _ => (hg _ _ _).bits_mono hl) D
      (fun _ => (hx _ _ _).mono le_rfl (fun _ h => h.mono hu)) z hz hs).mono
        (Nat.mul_le_mul_right _ hd) (fun _ h => h)

lemma three (ha : 2 ≤ a) (hd : d ≤ a) {D D' f g h : Mat d V}
    (c₁ : Cert B t a n P T f) (c₂ : Cert B t a n P T g) (c₃ : Cert B t a n P T h)
    (W : Fin k → V) (hc : Columns a A D)
    (he : D-D' = f+g+h) (hp : Pass B (charge a t) (anchor a) P W D D') :
    ∃ J₁ J₂ J₃ : Mat d V, c₁.C.ker ≤ J₁.ker ∧ c₂.C.ker ≤ J₂.ker ∧ c₃.C.ker ≤ J₃.ker ∧
      Columns ((test a)^5) A J₁ ∧ Columns ((test a)^5) A J₂ ∧ Columns ((test a)^5) A J₃ ∧
      ∀ i, Thick B (charge a t + d*charge a t) (RBox (endBits (anchor a)) W)
        ((D-J₁-J₂-J₃) (Pi.single i 1)) := by
  have h5 : a ≤ a^5 := Nat.le_self_pow (by decide) _
  have ht := test_ge a
  obtain ⟨R₁,R₂,R₃,h₁,h₂,h₃,hs,hs₁,hs₂,hs₃,hs'⟩ :=
    Short.three_projection (ha.trans h5) (hd.trans h5) c₁.small c₂.small c₃.small
  let Q := (LinearMap.id : Mat d (X d)) - R₁ - R₂ - R₃
  have hc' {R : Mat d (X d)} (hr : ∀ i, SmallVec (2^(test a)) (R (Pi.single i 1))) :
      Columns ((test a)^5) A (D.comp R) :=
    fun i => (hc.mono ht).eval (ha.trans ht) (hd.trans ht) (hr i)
  refine ⟨D.comp R₁,D.comp R₂,D.comp R₃,?_,?_,?_,hc' hs₁,hc' hs₂,hc' hs₃,fun i => ?_⟩
  · rw [c₁.ker]
    exact fun z hz => LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,h₁ z hz,map_zero])
  · rw [c₂.ker]
    exact fun z hz => LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,h₂ z hz,map_zero])
  · rw [c₃.ker]
    exact fun z hz => LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,h₃ z hz,map_zero])
  · let z := Q (Pi.single i 1)
    have hz : z ∈ (c₁.R ⊔ c₂.R ⊔ c₃.R).dualCoannihilator := hs _
    rw [Submodule.dualCoannihilator_sup_eq,Submodule.dualCoannihilator_sup_eq] at hz
    have hsm : SmallVec (2^(test a)) z := hs' i
    have hu := thick_add (thick_add (c₁.checks z hz.1.1 hsm) (c₂.checks z hz.1.2 hsm))
      (c₃.checks z hz.2 hsm)
    have hx : Thick B (charge a t) (RBox (anchor a) P) ((D-D') z) := by
      rw [he,LinearMap.add_apply,LinearMap.add_apply]
      exact hu.mono (by unfold charge; omega) (fun _ h => h.mono (by unfold anchor; omega))
    simpa only [z,Q,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
      using hp z (hsm.bits_mono (anchor_ge _)) hx

end Cyclic.Orders.Drop.Metric
end
