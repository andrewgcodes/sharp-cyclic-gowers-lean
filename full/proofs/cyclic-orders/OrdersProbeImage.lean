import OrdersClockReturn
import OrdersOrderedAtom

/-! One test at a random difference controls an entire cyclic
image by a small list of translates, except on a rare event.
It does not require individual vanishing of the homomorphism. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n l : ℕ} [NeZero p] {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}

def Covered (U : Vec r) (W : Submodule ℝ (Vec r)) (D : ℝ) (n : ℕ)
    (P : ZMod p →+ Space U W) :=
  ∃ a : Fin (2^n) → ZMod p,
    ∀ t, ∃ i, Close (step U W) D (P t-P (a i))

lemma cover (P : ZMod p →+ Space U W)
    (h : eps n ≤ pr (fun t => Close (step U W) D (P t))) :
    Covered U W (D+D) (n+1) P := by
  obtain ⟨v,_,_,hv⟩ := Ordered.tag_cover h
  refine ⟨v,fun t => ?_⟩
  obtain ⟨i,x,y,hx,hy,he,_⟩ := hv t
  have h' := hx.add hy.neg
  rw [← sub_eq_add_neg,← map_sub,
    show x-y=t-v i from (sub_eq_sub_iff_add_eq_add.mpr (by rw [he,add_comm]))] at h'
  exact ⟨i,by rwa [← map_sub]⟩

def Detects (U : Vec r) (W : Submodule ℝ (Vec r)) (D : ℝ) (n : ℕ)
    (P : ZMod p →+ Space U W) (t : ZMod p) :=
  Close (step U W) D (P t) → Covered U W (D+D) (n+1) P

theorem failure (P : ZMod p →+ Space U W) :
    pr (fun t => ¬ Detects U W D n P t) ≤ eps n := by
  by_cases h : eps n ≤ pr (fun t => Close (step U W) D (P t))
  · have hh (t) : Detects U W D n P t := fun _ => cover P h
    simp [hh,pr,Law.probability,(eps_pos n).le]
  apply le_trans _ (not_le.mp h).le
  exact Cube.pr_mono fun t ht => of_not_not fun hn => ht (fun hx => (hn hx).elim)

theorem simultaneous (S : Finset (ZMod p →+ Space U W)) (hS : S.card ≤ 2^l) :
    pr (fun t => ¬ ∀ P ∈ S, Detects U W D (l+n) P t) ≤ eps n := by
  have hu := Cube.pr_union_bound (fun P : S => failure (D:=D) (n:=l+n) P.val)
  refine le_trans (Cube.pr_mono ?_) (hu.trans ?_)
  · intro t ht
    obtain ⟨P,h⟩ := not_forall.mp ht
    obtain ⟨hP,h⟩ := not_forall.mp h
    exact ⟨⟨P,hP⟩,h⟩
  rw [Counting.size,Fintype.card_coe,eps,eps,pow_add]
  have he : (S.card:ℝ) ≤ 2^l := by exact_mod_cast hS
  field_simp
  exact he

#print axioms simultaneous
end Cyclic.Orders.Joint.Probe
end
