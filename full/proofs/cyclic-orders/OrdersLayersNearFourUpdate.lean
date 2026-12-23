import OrdersLayersNearFourSample
import OrdersLayersNearFourAxis
import OrdersMomentsNearFourPhi
import OrdersPromoteNearFourLocal

/-! A nonlinear update depends on a common finite sample and the
current clock. Accuracy is needed for the gain alone. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Sweep
open Finset Gowers Gowers.Glue Selector
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p d m T n : ℕ} [NeZero p] {η R L : ℝ}
  {i : Fin (d+1)} {ρ : DistFn p (d+1)} {F : X p d → Candidate m}
  {f : ZMod p → ℝ} {g : X p (d+1) → ℝ}

def step (i : Fin (d+1)) (F : X p d → Candidate m) (R η : ℝ)
    (z : Fin T → ZMod p) (g : X p (d+1) → ℝ) (x : X p (d+1)) :=
  let a := eraseAxis i x
  update m η R (F a).y ((g ∘ axis i a) ∘ z)
    (fun j => phi ((F a).α j) ∘ z) (fun j => phi ((F a).α j) (x i))

omit [NeZero p] in
lemma step_axis (a : X p d) (y : ZMod p) (z : Fin T → ZMod p) :
    step i F R η z g (axis i a y) =
      update m η R (F a).y ((g ∘ axis i a) ∘ z)
        (fun j => phi ((F a).α j) ∘ z) (fun j => phi ((F a).α j) y) := by
  unfold step
  rw [erase_axis,axis_same]

lemma step_unit (z : Fin T → ZMod p) : unit (step i F R η z g) := by
  intro x
  exact update_bound _ _ _ _ _ _ (fun _ => phi_bound _ _)

theorem step_stable [NeZero T] (hη : 0 < η) (hu : η ≤ 1) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hg : unit g) (w : Seed p)
    (hm : ∀ (a a' : X p d) (z : Fin T → ZMod p) (y y' : ZMod p) (δ : ℝ), 0 ≤ δ → δ ≤ L⁻¹ →
      ρ (axis i a y) (axis i a' y') ≤ δ → (∀ l, ρ (axis i a (z l)) (axis i a' (z l)) ≤ δ) →
      Matching R (L*δ) (F a).y (F a').y
        (fun j l => phi ((F a).α j) (z l)) (fun j l => phi ((F a').α j) (z l))
        (fun j => phi ((F a).α j) y) (fun j => phi ((F a').α j) y')) :
    Stable ⟨i,ρ,T,w.1,w.2⟩ (sensitivity m η * L) g (step i F R η (site (T := T) w) g) := by
  have split_axis (x : X p (d+1)) : ∃ a y, x = axis i a y :=
    ⟨_,_,(axis_erase i x).symm⟩
  intro x x'
  obtain ⟨a,y,rfl⟩ := split_axis x
  obtain ⟨a',y',rfl⟩ := split_axis x'
  intro δ ε hd he hout hsamp hchild
  simp only [replace,update_axis] at hsamp hchild
  rw [step_axis,step_axis]
  exact update_stable_of_local (m := m) (y := (F a).y) (y' := (F a').y) (F a).card hη hu hR hL hd he
    (fun h => hm a a' (site w) y y' δ hd h hout hsamp) (fun _ => hg _)
    (fun _ _ => phi_bound _ _) (fun _ => phi_bound _ _) (fun _ => phi_bound _ _) hchild

def gain (η : ℝ) (m : ℕ) := η^5 / (10^9 * ((m:ℝ)+2)^2)

theorem step_ip (hη : 0 < η) (hu : η ≤ 1) (hR : 1 ≤ R) (hg : unit g)
    (z : Fin T → ZMod p) [NeZero T] (U : X p d → Prop) (ξ : X p d → ZMod p)
    (hw : ∀ a, U a → ∃ j, (F a).y j ≤ R ∧ phi ((F a).α j) = chi (ξ a))
    (hs : ∀ a, U a → η^2/16 ≤ freqMass f a (ξ a) ∧ η/2 ≤ coeff (g ∘ axis i a) (ξ a)) :
    Cube.pr (fun a => U a ∧ Adequate η (g ∘ axis i a) (fun j => phi ((F a).α j)) z)
      * gain η m ≤ ip (S f) (step i F R η z g) := by
  rw [ip_axis i,pr_expect,expect_mul]
  apply expect_le_expect
  intro a _
  simp only [ip,Function.comp_apply,S_axis,step_axis]
  split
  next h =>
    obtain ⟨j,hj,he⟩ := hw a h.1
    obtain ⟨hs',hh⟩ := hs a h.1
    rw [one_mul]
    exact phi_update_lower (F a).card hη hu (zero_lt_one.trans_le hR)
      (fun _ => hg _) h.2 (faceFn f a) (ξ a) hs' hh j hj he
  rw [zero_mul]
  exact phi_update_nonneg (faceFn f a)

#print axioms step_stable
#print axioms step_ip
end Cyclic.Orders.NearFour.Sweep
end
